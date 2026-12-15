"""Linear mixtures of measured H200 traces. No simulated workload waveforms."""

import numpy as np

from probe import FRAMES, RATE, compress, packets


SIZES = (1, 2, 4, 8)
CONDITIONS = ("inference", "training_full", "training_lora")


def background_plan(seed, index):
    rng = np.random.default_rng([seed, index])
    donors = np.delete(np.arange(10), index)
    return list(zip(rng.permutation(donors), rng.integers(1, FRAMES, size=9)))


def pool(energies):
    return packets(energies[None], "scales", 5)[0]


def mix(raw, original, seed):
    """Inputs: [condition, replicate, sample] and signed mean + eight energies."""
    shape = (len(SIZES), len(CONDITIONS), 10, 25, 5)
    direct = np.empty(shape, dtype=np.float32)
    shortcut = np.empty_like(direct)
    for index in range(10):
        current = np.zeros(5 * RATE, dtype=np.float32)
        energy = np.zeros((FRAMES, 9), dtype=np.float64)
        donors = iter(background_plan(seed, index))
        total = 1
        for position, size in enumerate(SIZES):
            while total < size:
                donor, offset = next(donors)
                current += np.roll(raw[0][donor], int(offset) * (5 * RATE // FRAMES))
                energy += np.roll(original[0][donor], int(offset), axis=0)
                total += 1
            for condition in range(len(CONDITIONS)):
                approximation = (energy + original[condition][index]) / size**2
                shortcut[position, condition, index] = pool(approximation)
                if size == 1:
                    measured = original[condition][index]
                else:
                    averaged = (current + raw[condition][index]) / size
                    measured = compress(averaged)
                direct[position, condition, index] = pool(measured)
    return direct, shortcut
