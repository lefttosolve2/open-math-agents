"""Certified enclosure for bb84-one-way-error-threshold.

Exact-arithmetic check of the exponent inequality proved in README.md:
at p=1303/10000, with iid noisy preprocessing flip probability q=372/1000,
for every admissible t=q_Y in [0,p],
    Q(t) := Tr sqrt(rho_t) sqrt(sigma_t)  >  2*sqrt(pt*(1-pt)),
where rho_t,sigma_t are Eve's one-copy conditional states and
pt=p+q-2pq is Bob's effective bit-error probability.  By the quantum
Chernoff theorem + Audenaert's Holevo/trace-distance bound (README),
this strict exponent inequality gives a positive one-way key rate at p
for every admissible Bell-diagonal state, for all sufficiently long
noisy repetition blocks.  Upper end: published (2-sqrt2)/4 < 0.14645,
checked exactly below.  Standard library only; Fractions throughout.
"""
import json
from fractions import Fraction
from math import isqrt

P = Fraction(1303, 10000)
Q = Fraction(372, 1000)
N = 4000
SCALE = 10**15

def sqrt_lower(x):
    assert x >= 0
    return Fraction(isqrt(x.numerator * SCALE * SCALE // x.denominator), SCALE)

def sqrt_upper(x):
    lo = sqrt_lower(x)
    return lo if lo * lo == x else lo + Fraction(1, SCALE)

K = Q * (1 - Q)
A = (1 - 4 * K) / K

def sector_Q_lower(clo, chi):
    # Q_sector = 1 - A*D/(1+2 sqrt D), D=K(1-c^2), decreasing in D
    # (README), so use the largest D on the interval, i.e. smallest c^2.
    ulo = Fraction(0) if clo <= 0 <= chi else min(clo * clo, chi * chi)
    D = K * (1 - ulo)
    # lower bound: subtract an upper bound of the fraction
    return 1 - A * D / (1 + 2 * sqrt_lower(D))

def main():
    pt = P + Q - 2 * P * Q
    thr = 2 * sqrt_upper(pt * (1 - pt))
    best = None
    for i in range(N):
        a, b = P * i / N, P * (i + 1) / N
        c0 = sorted((1 - 3 * P + 2 * t) / (1 - P) for t in (a, b))
        c1 = sorted(1 - 2 * t / P for t in (a, b))
        v = (1 - P) * sector_Q_lower(*c0) + P * sector_Q_lower(*c1)
        if best is None or v < best:
            best = v
    print("p =", P, " q =", Q, " pt =", pt)
    print("certified lower bound on min_t Q(t):", best, "=", float(best))
    print("certified upper bound on 2*sqrt(pt(1-pt)):", thr, "=", float(thr))
    print("margin >", float(best - thr))
    assert best > thr
    # (2-sqrt(2))/4 < 14645/100000  <=>  2-4*0.14645=1.4142 < sqrt2
    assert Fraction(14142, 10000) ** 2 < 2
    lo, hi = P, Fraction(14645, 100000)
    print(json.dumps({"interval": [str(lo), str(hi)]}))

if __name__ == "__main__":
    main()
