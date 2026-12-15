"""A 100-byte, one-second packet for five scale measurements at 25 Hz."""

import numpy as np


def encode(energy):
    """Return one packet per second. Header: 10 little-endian half-floats."""
    if energy.shape[-2:] != (25, 5):
        raise ValueError("Expected complete seconds with five channels at 25 Hz")
    if not np.isfinite(energy).all() or (energy < 0).any():
        raise ValueError("Scale measurements must be finite and nonnegative")
    log_values = np.log2(np.maximum(energy, 1e-30))
    low = log_values.min(axis=-2)
    high = log_values.max(axis=-2)
    bounds = np.concatenate([low, high], axis=-1).astype("<f2")
    low, high = np.split(bounds.astype(float), 2, axis=-1)
    width = np.maximum(high - low, 1e-9)
    unit = (log_values - low[..., None, :]) / width[..., None, :]
    codes = np.rint(31 * unit.clip(0, 1)).astype(np.uint8)
    bits = (codes[..., None] >> np.arange(4, -1, -1, dtype=np.uint8)) & 1
    bits = bits.reshape(*energy.shape[:-2], 625)
    payload = np.packbits(bits, axis=-1)
    # 20 bytes of bounds + 79 packed bytes + version. Seven pad bits are zero.
    version = np.ones((*energy.shape[:-2], 1), dtype=np.uint8)
    return np.concatenate([np.ascontiguousarray(bounds).view(np.uint8), payload, version], axis=-1)


def decode(packets):
    if packets.dtype != np.uint8 or packets.shape[-1] != 100 or (packets[..., -1] != 1).any():
        raise ValueError("Unrecognized meter packet")
    bounds = np.ascontiguousarray(packets[..., :20]).view("<f2").astype(float)
    low, high = np.split(bounds, 2, axis=-1)
    if not np.isfinite(bounds).all() or (high < low).any():
        raise ValueError("Invalid packet bounds")
    bits = np.unpackbits(packets[..., 20:-1], axis=-1, count=625)
    bits = bits.reshape(*packets.shape[:-1], 25, 5, 5)
    codes = bits @ np.array([16, 8, 4, 2, 1])
    log_values = low[..., None, :] + codes * (high - low)[..., None, :] / 31
    return np.exp2(log_values)


def round_trip(readings):
    seconds = readings.reshape(-1, 25, 5)
    return decode(encode(seconds)).reshape(readings.shape)
