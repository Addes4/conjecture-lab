import math
import random
from statistics import fmean


def block_interval(values, width=7, draws=5000):
    rng = random.Random(20261215)
    count = len(values)
    # A block spanning the entire sample only rotates the observations.
    if count <= width:
        return None
    results = []
    for _ in range(draws):
        sample = []
        for _ in range(math.ceil(count / width)):
            start = rng.randrange(count)
            sample.extend(values[(start + offset) % count] for offset in range(width))
        results.append(fmean(sample[:count]))
    results.sort()
    return [results[int(draws * 0.025)], results[int(draws * 0.975)]]
