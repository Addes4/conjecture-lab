"""Matched, randomized second campaign. The observation unit is a complete run."""

from copy import deepcopy
from datetime import datetime, timezone
import random

import torch
from torch import nn
from torch.nn import functional as functional

from capture import SamplingError, gpu_sensors, measure
from workloads import heat_solver


FAMILIES = ("Transformer", "GRU", "Conv", "Mixer")
TASKS = ("training", "batch", "fine_tuning", "generation", "concurrent")
BATCHES = (16, 128)
WIDTH = 256
CONTEXT = 64
VOCAB = 512


class Block(nn.Module):
    def __init__(self, family):
        super().__init__()
        self.family = family
        self.norm = nn.LayerNorm(WIDTH)
        if family == "Transformer":
            self.qkv = nn.Linear(WIDTH, WIDTH * 3)
            self.projection = nn.Linear(WIDTH, WIDTH)
        elif family == "GRU":
            self.recurrent = nn.GRU(WIDTH, WIDTH, batch_first=True)
        elif family == "Conv":
            self.conv = nn.Conv1d(WIDTH, WIDTH, 5)
        elif family == "Mixer":
            self.mix = nn.Parameter(torch.randn(CONTEXT, CONTEXT) / CONTEXT**0.5)
        else:
            raise ValueError(family)
        self.ffn = nn.Sequential(nn.LayerNorm(WIDTH), nn.Linear(WIDTH, 2 * WIDTH),
                                 nn.GELU(), nn.Linear(2 * WIDTH, WIDTH))

    def forward(self, inputs):
        values = self.norm(inputs)
        if self.family == "Transformer":
            projections = self.qkv(values).chunk(3, dim=-1)
            heads = [item.reshape(-1, CONTEXT, 4, WIDTH // 4).transpose(1, 2)
                     for item in projections]
            attention = functional.scaled_dot_product_attention(*heads, is_causal=True)
            update = self.projection(attention.transpose(1, 2).reshape_as(values))
        elif self.family == "GRU":
            update, _ = self.recurrent(values)
        elif self.family == "Conv":
            padded = functional.pad(values.transpose(1, 2), (4, 0))
            update = self.conv(padded).transpose(1, 2)
        else:
            update = self.mix.tril() @ values
        residual = inputs + update
        return residual + self.ffn(residual)


def model_step(family, task, batch, seed, device="cuda"):
    torch.manual_seed(seed)
    model = nn.Sequential(nn.Embedding(VOCAB, WIDTH), Block(family), Block(family),
                          Block(family), nn.LayerNorm(WIDTH), nn.Linear(WIDTH, VOCAB)).to(device)
    optimizer = torch.optim.AdamW(model.parameters(), lr=0.0003)
    start = torch.randint(VOCAB, (batch, 1), device=device)
    position = torch.arange(CONTEXT + 1, device=device)
    tokens = (start + position) % VOCAB

    def train():
        optimizer.zero_grad(set_to_none=True)
        logits = model(tokens[:, :-1])
        loss = functional.cross_entropy(logits.flatten(0, 1), tokens[:, 1:].reshape(-1))
        loss.backward()
        optimizer.step()

    for _ in range(8):
        train()
    if task == "fine_tuning":
        model.requires_grad_(False)
        model[-1].requires_grad_(True)
        tokens = (start + 3 * position) % VOCAB
    if task in ("training", "fine_tuning"):
        return train

    if task == "concurrent":
        replica = deepcopy(model).eval()
        stream = torch.cuda.Stream()
        torch.cuda.synchronize()

        def concurrent():
            # Queue a separate inference job and update; overlap depends on scheduling.
            with torch.cuda.stream(stream), torch.inference_mode():
                replica(tokens[:, :-1])
            train()

        return concurrent

    model.eval()
    prompt = tokens[:, :-1]

    @torch.inference_mode()
    def infer():
        nonlocal prompt
        logits = model(prompt)
        if task == "generation":
            next_token = logits[:, -1].argmax(dim=-1, keepdim=True)
            prompt = torch.cat((prompt[:, 1:], next_token), dim=1)

    return infer


def make_plan(seed, sku):
    plan = [(family, task, batch) for family in FAMILIES for task in TASKS for batch in BATCHES]
    plan.extend([("Heat", "scientific", 0), ("FFT", "scientific", 0)])
    random.Random(f"{seed}-{sku}").shuffle(plan)
    return plan


def session(sku, seed):
    torch.set_num_threads(2)
    torch.set_float32_matmul_precision("high")
    hardware = {"torch": str(torch.__version__), "device": "cuda", "threads": 2}
    readers = gpu_sensors(hardware)
    if not {"power", "gpu", "memory_busy", "clock", "temperature"} <= readers.keys():
        raise RuntimeError(f"Incomplete sensor set: {list(readers)}")
    runs = []
    for index, (family, task, batch) in enumerate(make_plan(seed, sku)):
        for attempt in range(3):
            torch.manual_seed(seed)
            if family == "Heat":
                step = heat_solver("cuda")
            elif family == "FFT":
                field = torch.randn(2048, 2048, device="cuda")
                step = lambda: torch.fft.rfft2(field)
            else:
                step = model_step(family, task, batch, seed)
            torch.cuda.synchronize()
            try:
                started = datetime.now(timezone.utc).isoformat(timespec="seconds")
                samples = measure(step, "cuda", readers, 80, 0.1)
                break
            except SamplingError:
                if attempt == 2:
                    raise
        runs.append({
            "id": f"{sku}-{seed}-{index:02d}", "session": f"{sku}-{seed}",
            "sku": sku, "hardware": hardware, "seed": seed, "family": family,
            "task": task, "batch": batch, "started": started, "retries": attempt,
            "interval_ms": 100, "samples": samples,
        })
    return runs
