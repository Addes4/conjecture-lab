"""Record a randomized, balanced study using only aggregate host/device sensors."""

import argparse
import json
import platform
import random
import subprocess
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path

import psutil
import torch

from workloads import FAMILIES, TASKS, make_step


class SamplingError(RuntimeError):
    pass


def cpu_model():
    if platform.system() == "Darwin":
        return subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
    if platform.system() == "Linux":
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                return line.partition(":")[2].strip()
    return platform.processor() or platform.machine()


def gpu_sensors(hardware):
    import pynvml as nv

    nv.nvmlInit()
    props = torch.cuda.get_device_properties(0)
    # Match the visible CUDA device even if CUDA_VISIBLE_DEVICES reordered it.
    if nv.nvmlDeviceGetCount() == 1:
        handle = nv.nvmlDeviceGetHandleByIndex(0)
    else:
        uuid = str(props.uuid).removeprefix("GPU-")
        handle = nv.nvmlDeviceGetHandleByUUID("GPU-" + uuid)
    hardware.update(gpu=props.name, vram_bytes=props.total_memory,
                    driver=nv.nvmlSystemGetDriverVersion())
    readers = {
        "gpu": lambda: nv.nvmlDeviceGetUtilizationRates(handle).gpu,
        "memory_busy": lambda: nv.nvmlDeviceGetUtilizationRates(handle).memory,
        "power": lambda: nv.nvmlDeviceGetPowerUsage(handle) / 1000,
        "clock": lambda: nv.nvmlDeviceGetClockInfo(handle, nv.NVML_CLOCK_SM),
        "temperature": lambda: nv.nvmlDeviceGetTemperature(handle, nv.NVML_TEMPERATURE_GPU),
    }
    supported = {}
    for name, read in readers.items():
        try:
            read()
            supported[name] = read
        except (nv.NVMLError_NotSupported, nv.NVMLError_NoPermission):
            continue
    if not supported:
        raise RuntimeError("No aggregate GPU sensors available via NVML.")
    return supported


def host_counters():
    # macOS may cache the machine-wide total. Sum fresh per-core ticks instead.
    cores = psutil.cpu_times(percpu=True)
    user = sum(core.user + core.nice for core in cores)
    kernel = sum(core.system for core in cores)
    idle = sum(core.idle + getattr(core, "iowait", 0) for core in cores)
    net = psutil.net_io_counters()
    return user, kernel, idle, net.bytes_sent + net.bytes_recv


def host_sample(previous, current, seconds):
    user, kernel, idle, traffic = [new - old for old, new in zip(previous, current)]
    total = user + kernel + idle
    if total <= 0 or min(user, kernel, idle) < 0:
        raise SamplingError("CPU counters stalled or reset; try a longer interval.")
    return {
        "cpu": round(100 * (user + kernel) / total, 3),
        "user": round(100 * user / total, 3),
        "kernel": round(100 * kernel / total, 3),
        "ram": psutil.virtual_memory().percent,
        "network": round(max(0, traffic) / 1024 / seconds, 3),
    }


def measure(step, device, readers, count, period):
    stop = threading.Event()

    def compute():
        while not stop.is_set():
            step()
            if device == "cuda":
                torch.cuda.synchronize()

    samples = []
    with ThreadPoolExecutor(max_workers=1) as pool:
        worker = pool.submit(compute)
        try:
            time.sleep(0.25)
            if not readers:
                previous = host_counters()
            start = last = time.monotonic()
            for index in range(1, count + 1):
                if worker.done():
                    worker.result()
                deadline = start + index * period
                time.sleep(max(0, deadline - time.monotonic()))
                if readers:
                    # A cloud host can include other tenants. Only sample our GPU.
                    values = {name: read() for name, read in readers.items()}
                    now = time.monotonic()
                else:
                    current = host_counters()
                    now = time.monotonic()
                    values = host_sample(previous, current, now - last)
                    previous = current
                if now - deadline >= period:
                    raise SamplingError("Missed a sample; retry with a longer interval.")
                samples.append({"ms": round((now - start) * 1000, 3), **values})
                last = now
        finally:
            stop.set()
        worker.result()
    return samples


def capture(args):
    torch.set_num_threads(args.threads)
    hardware = {
        "cpu": cpu_model(), "cores": psutil.cpu_count(), "ram_bytes": psutil.virtual_memory().total,
        "platform": platform.platform(), "device": args.device, "threads": args.threads,
        "torch": str(torch.__version__),
    }
    readers = {}
    if args.device == "cuda":
        readers = gpu_sensors(hardware)
    plan = []
    for repeat in range(args.repeats):
        seed = args.seed + repeat
        for family in FAMILIES:
            for task in TASKS:
                plan.append((family, task, seed))
        plan.append(("Heat", "scientific", seed))
    random.Random(args.seed).shuffle(plan)

    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x") as output:
        for index, (family, task, seed) in enumerate(plan, 1):
            print(f"[{index}/{len(plan)}] {family} · {task} · seed {seed}", flush=True)
            for attempt in range(3):
                step = make_step(family, task, seed, args.device, args.batch)
                started = datetime.now(timezone.utc).isoformat(timespec="seconds")
                try:
                    samples = measure(step, args.device, readers, args.samples, args.interval / 1000)
                    break
                except SamplingError as error:
                    if attempt == 2:
                        raise
                    print(f"{error} Discarding this attempt and restarting the run.", flush=True)
            run = {
                "id": f"{index:03}", "family": family, "task": task, "seed": seed,
                "batch": args.batch, "hardware": hardware, "started": started,
                "interval_ms": args.interval, "retries": attempt, "samples": samples,
            }
            output.write(json.dumps(run, separators=(",", ":"), allow_nan=False) + "\n")
            output.flush()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="New .jsonl file, one line per complete run")
    parser.add_argument("--device", choices=["cpu", "cuda"], default="cpu")
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--batch", type=int, default=128)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--interval", type=int, default=100, help="Sampling period in milliseconds")
    parser.add_argument("--samples", type=int, default=128)
    options = parser.parse_args()
    if min(options.threads, options.batch, options.repeats) < 1:
        parser.error("Threads, batch and repeats must be positive.")
    if options.interval < 20 or options.samples < 64 or options.samples % 8:
        parser.error("Use at least 20 ms and a multiple of 8 samples (at least 64).")
    capture(options)
