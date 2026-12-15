from bisect import bisect_right
from math import exp, log

VOL = {"BTC": .02, "ETH": .03, "SOL": .04, "XRP": .04}


def latest(stream, second):
    position = bisect_right(stream, second, key=lambda point: point[0]) - 1
    if position < 0:
        return None
    received, stamp, bid, ask, lag = stream[position]
    age = second * 1000 - stamp
    if received > second or age < lag or not 0 < bid < ask < 10000:
        return None
    return [bid, ask, age, lag]


def sensitivity(spot, low, high, scale):
    # Constants common to all candidate brackets cancel in this ranking.
    left = log(low / spot) / scale
    right = log(high / spot) / scale
    return exp(-0.5 * left ** 2) - exp(-0.5 * right ** 2)
