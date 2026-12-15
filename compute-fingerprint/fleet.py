"""Simultaneous workload experiment. Reduce readings before persistence."""

import gzip
import json
import multiprocessing
import random
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from statistics import fmean, pstdev


FAMILIES = ("Transformer", "GRU", "Conv", "Mixer")
MODES = ("inference", "one", "all", "different_batch")


def plan(sku):
    conditions = []
    for seed in (201, 202, 203):
        for index, family in enumerate(FAMILIES):
            for batch in (16, 128):
                slot = (seed + index + int(batch == 128)) % 4
                for mode in MODES:
                    conditions.append((seed, family, batch, mode, slot))
    random.Random(sku + "-fleet-731").shuffle(conditions)
    return conditions


def assignment(mode, slot, card, batch):
    if mode == "all" or (mode == "one" and slot == card):
        return "training", batch
    if mode == "different_batch" and slot == card:
        return "batch", 144 - batch
    return "batch", batch


def worker(card, design, barrier, stop):
    import torch
    from validation import model_step

    torch.set_num_threads(1)
    torch.set_float32_matmul_precision("high")
    torch.cuda.set_device(card)
    try:
        for seed, family, batch, mode, slot in design:
            task, size = assignment(mode, slot, card, batch)
            step = model_step(family, task, size, seed * 4 + card)
            torch.cuda.synchronize()
            barrier.wait()
            while not stop.is_set():
                step()
                torch.cuda.synchronize()
            del step
            barrier.wait()
    except BaseException:
        barrier.abort()
        raise


def sample(nv, handles):
    start = time.monotonic()
    utilization = [nv.nvmlDeviceGetUtilizationRates(handle) for handle in handles]
    watts = [nv.nvmlDeviceGetPowerUsage(handle) / 1000 for handle in handles]
    clock = [nv.nvmlDeviceGetClockInfo(handle, nv.NVML_CLOCK_SM) for handle in handles]
    elapsed = time.monotonic() - start
    return {
        "watts": round(sum(watts), 3), "busy": fmean(item.gpu for item in utilization),
        "memory": fmean(item.memory for item in utilization), "clock": fmean(clock),
        "spread": round(pstdev(item.gpu for item in utilization), 4),
        "query_ms": round(elapsed * 1000, 3),
    }


def observe(nv, handles):
    time.sleep(1)
    start = time.monotonic()
    samples = []
    for index in range(1, 51):
        time.sleep(max(0, start + index / 10 - time.monotonic()))
        fields = sample(nv, handles)
        fields["ms"] = round(1000 * (time.monotonic() - start), 3)
        samples.append(fields)
    return samples


def collect(sku, path):
    import pynvml as nv
    import torch

    nv.nvmlInit()
    if nv.nvmlDeviceGetCount() != 4 or torch.cuda.device_count() != 4:
        raise ValueError("Expected four isolated visible devices")
    handles = [nv.nvmlDeviceGetHandleByIndex(index) for index in range(4)]
    names = {nv.nvmlDeviceGetName(handle) for handle in handles}
    if len(names) != 1:
        raise ValueError("Expected the same GPU type across the allocation")
    device = names.pop()
    hardware = {"gpu": device, "count": 4, "driver": nv.nvmlSystemGetDriverVersion(),
                "torch": str(torch.__version__)}
    sample(nv, handles)
    context = multiprocessing.get_context("spawn")
    barrier = context.Barrier(5, timeout=100)
    stop = context.Event()
    design = plan(sku)
    workers = [context.Process(target=worker, args=(index, design, barrier, stop)) for index in range(4)]
    for process in workers:
        process.start()
    runs = []
    try:
        for index, (seed, family, batch, mode, slot) in enumerate(design):
            stop.clear()
            barrier.wait()
            started = datetime.now(timezone.utc).isoformat(timespec="seconds")
            samples = observe(nv, handles)
            stop.set()
            barrier.wait()
            runs.append({
                "id": f"{sku}-{index:03}", "sku": sku, "hardware": hardware, "seed": seed,
                "family": family, "batch": batch, "mode": mode, "slot": slot,
                "started": started, "interval_ms": 100, "samples": samples,
            })
    finally:
        stop.set()
        for process in workers:
            process.join(timeout=5)
            if process.is_alive():
                process.terminate()
        nv.nvmlShutdown()
    if not all(process.exitcode == 0 for process in workers):
        raise RuntimeError("Incomplete worker execution")
    path.write_bytes(gzip.compress(json.dumps(runs, allow_nan=False, separators=(",", ":")).encode(), mtime=0))


if __name__ == "__main__":
    collect(sys.argv[1], Path(sys.argv[2]))
