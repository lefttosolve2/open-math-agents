"""Replay the exact arithmetic sharpening of Qiu's Ising lower bound."""
import json
from fractions import Fraction as F
from math import factorial


def atanh_bounds(x, n=16):
    assert 0 <= x < 1
    lower = sum((x ** (2*k+1) / (2*k+1) for k in range(n)), F(0))
    tail = x ** (2*n+1) / ((2*n+1) * (1-x*x))
    return lower, lower+tail


def log_bounds(q):
    assert q >= 1
    lo, hi = atanh_bounds((q-1)/(q+1))
    return 2*lo, 2*hi


def enclosure():
    U = F(1182583, 250000)
    theta = F(1457355254, 10**12)
    gamma = F(8382656215, 10**12)
    p = F(248462, 10**6)
    log_k_lo, _ = log_bounds(F(5, 4))
    _, log_ratio_hi = log_bounds(5/U)
    assert 0 < theta < log_k_lo
    assert log_ratio_hi < p*log_k_lo
    d = gamma - p*theta
    assert d > 0
    exp_lower = sum((d**k / factorial(k) for k in range(6)), F(0))
    u = exp_lower / U
    assert F(677, 3177) <= u < 1
    lo, _ = atanh_bounds(u)
    grid = 10**12
    lower = F(lo.numerator*grid // lo.denominator, grid)
    assert lower > F("0.2164203058")
    # Theorem 1.1 of Qiu, arXiv:2611.31872v1, supplies the unchanged upper end.
    return lower, F("0.2293910295")


if __name__ == "__main__":
    print(json.dumps({"interval": [str(x) for x in enclosure()]}))
