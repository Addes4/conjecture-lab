"""Small, matched next-token workloads with no downloaded data or weights."""

import time

import torch
from torch import nn


FAMILIES = ("MLP", "GRU")
TASKS = ("training", "batch", "fine_tuning", "generation", "mixed")
VOCAB = 128
CONTEXT = 16
WIDTH = 128


class Predictor(nn.Module):
    def __init__(self, family):
        super().__init__()
        self.embedding = nn.Embedding(VOCAB, 32)
        if family == "MLP":
            self.encoder = nn.Sequential(
                nn.Flatten(), nn.Linear(CONTEXT * 32, WIDTH), nn.GELU(),
                nn.Linear(WIDTH, WIDTH), nn.GELU(),
            )
        else:
            self.encoder = nn.GRU(32, WIDTH, batch_first=True)
        self.head = nn.Linear(WIDTH, VOCAB)

    def forward(self, tokens):
        hidden = self.encoder(self.embedding(tokens))
        if isinstance(self.encoder, nn.GRU):
            sequence, _ = hidden
            hidden = sequence[:, -1]
        return self.head(hidden)


def heat_solver(device):
    field = torch.rand((512, 512), device=device)

    def step():
        neighbors = field.roll(1, 0) + field.roll(-1, 0)
        neighbors += field.roll(1, 1) + field.roll(-1, 1)
        field.lerp_(neighbors * 0.25, 0.4)

    return step


def make_step(family, task, seed, device, batch_size):
    torch.manual_seed(seed)
    if task == "scientific":
        return heat_solver(device)

    model = Predictor(family).to(device)
    optimizer = torch.optim.SGD(model.parameters(), lr=0.05)
    starts = torch.randint(VOCAB, (batch_size, 1), device=device)
    offsets = torch.arange(CONTEXT + 1, device=device)
    tokens = (starts + offsets) % VOCAB

    def train():
        optimizer.zero_grad(set_to_none=True)
        logits = model(tokens[:, :-1])
        loss = nn.functional.cross_entropy(logits, tokens[:, -1])
        loss.backward()
        optimizer.step()

    # Reconstruct the same starting checkpoint for every task in a replicate.
    for _ in range(16):
        train()
    if task == "fine_tuning":
        model.embedding.requires_grad_(False)
        model.encoder.requires_grad_(False)
        tokens = (starts + 3 * offsets) % VOCAB

    @torch.inference_mode()
    def infer():
        model(tokens[:, :-1])

    prompt = tokens[:1, :-1]

    @torch.inference_mode()
    def generate():
        nonlocal prompt
        logits = model(prompt)
        next_token = logits.argmax(dim=1, keepdim=True)
        prompt = torch.cat((prompt[:, 1:], next_token), dim=1)

    started = time.monotonic()

    def mixed():
        # Time-share one device, switching every half second.
        if int((time.monotonic() - started) * 2) % 2:
            train()
        else:
            infer()

    if task in ("batch", "generation"):
        model.eval()
    return {
        "training": train, "batch": infer, "fine_tuning": train,
        "generation": generate, "mixed": mixed,
    }[task]
