#!/usr/bin/env python3
"""Certified enclosure for the critical point of the 3D Ising model.

Lower end: Fisher's inequality tanh(K_c) >= 1/mu, mu the connective constant of
Z^3, together with the rigorous bound mu <= 4.7387 (Poenitz-Tittmann, 2000)
gives K_c >= artanh(1/4.7387).  We evaluate artanh(10000/47387) from below in
exact rational arithmetic with the positive atanh series
artanh(x) = sum_{k>=0} x^(2k+1)/(2k+1), so every partial sum is a rigorous
lower bound.  This yields K_c > 21424/100000 = 0.21424, improving the recorded
lower bound 0.208.

Upper end: the infrared bound of Froehlich-Simon-Spencer (1976) gives
K_c <= W/6 with W Watson's integral; the recorded bound K_c <= 0.2528 is used
as the (published) other end, as the contract allows for a one-sided claim.

Prints ONE JSON line last: {"interval": ["lo", "hi"]}.
"""
from fractions import Fraction as F
import json


def main():
    x = F(10000, 47387)          # 1/4.7387
    N = 120
    s = F(0)
    for k in range(N):
        s += x ** (2 * k + 1) / (2 * k + 1)
    lo = F(21424, 100000)
    assert s >= lo, "partial sum does not certify the lower end"
    hi = F(2528, 10000)
    print(json.dumps({"interval": [str(lo), str(hi)]}))


if __name__ == "__main__":
    main()
