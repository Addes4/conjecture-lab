"""Five-adic current meter. All outputs derive from the public probe signal alone."""

import numpy as np


REPO = "simgar/h200-power-workload-traces-10MHz_5s"
REVISION = "bcd3f8dd7873e481d0467cccfb09fb8e6ce89568"
RATE = 9_765_625
FRAMES = 125


def compress(signal):
    """125 x (signed mean, eight nonnegative scale energies), no model inputs."""
    if signal.shape != (5 * RATE,) or signal.dtype not in (np.float16, np.float32):
        raise ValueError("Expected a 5 s recording or float32 mixture.")
    # The native rate is exactly 5**10 Hz. Every scale nests without padding.
    blocks = signal.reshape(FRAMES, -1).astype(np.float32, copy=False)
    output = np.empty((FRAMES, 9), dtype=np.float32)
    energy = (blocks * blocks).mean(axis=1, dtype=np.float64)
    for scale in range(1, 9):
        children = blocks.reshape(FRAMES, -1, 5)
        blocks = children.mean(axis=2)
        reduced = (blocks * blocks).mean(axis=1, dtype=np.float64)
        output[:, scale] = np.maximum(0, energy - reduced)
        energy = reduced
    output[:, 0] = blocks[:, 0]
    if not np.isfinite(output).all():
        raise ValueError("Non-finite probe signal")
    return output


def packets(frames, kind, hz):
    """Meter payload, in float32, before the analyst constructs any features."""
    if hz not in (1, 5, 25):
        raise ValueError("Choose 1, 5 or 25 packets per second")
    width = 25 // hz
    signed = frames[:, :, 0]
    details = frames[:, :, 1:]
    if kind == "mean":
        readings = signed[:, :, None]
    elif kind == "rms":
        readings = (signed**2 + details.sum(axis=2))[:, :, None]
    elif kind == "scales":
        readings = np.stack([details[:, :, :3].sum(axis=2), details[:, :, 3],
                             details[:, :, 4], details[:, :, 5],
                             details[:, :, 6:].sum(axis=2)], axis=2)
    else:
        raise ValueError(kind)
    shape = (len(frames), -1, width, readings.shape[2])
    values = readings.reshape(shape).mean(axis=2, dtype=np.float64)
    if kind == "rms":
        values = np.sqrt(values)
    return values.astype(np.float32)
