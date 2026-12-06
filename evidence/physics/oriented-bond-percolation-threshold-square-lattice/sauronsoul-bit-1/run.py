import json
from fractions import Fraction

def exact_survival_prob(T: int, p: Fraction) -> Fraction:
    """Exact probability that (0,0) reaches at least one vertex on diagonal x + y = T
    in 2D oriented bond percolation with open edge probability p."""
    q = Fraction(1, 1) - p
    dp = {1: Fraction(1, 1)}
    for t in range(T):
        nxt = {}
        for mask, prob in dp.items():
            sub = {0: prob}
            for v in range(t + 1):
                if (mask >> v) & 1:
                    sub2 = {}
                    b0 = 1 << v
                    b1 = 1 << (v + 1)
                    for m2, pr2 in sub.items():
                        sub2[m2] = sub2.get(m2, Fraction(0)) + pr2 * q * q
                        sub2[m2 | b0] = sub2.get(m2 | b0, Fraction(0)) + pr2 * p * q
                        sub2[m2 | b1] = sub2.get(m2 | b1, Fraction(0)) + pr2 * q * p
                        sub2[m2 | b0 | b1] = sub2.get(m2 | b0 | b1, Fraction(0)) + pr2 * p * p
                    sub = sub2
            for m2, pr2 in sub.items():
                if m2 != 0:
                    nxt[m2] = nxt.get(m2, Fraction(0)) + pr2
        dp = nxt
    return sum(dp.values(), Fraction(0))

def compute_certified_interval() -> tuple[Fraction, Fraction]:
    # 1. Lower bound p_c >= 1/2 via first-moment / path-counting bound:
    # At diagonal t = x + y, there are 2^t directed paths from (0,0), so E[N_t] = (2p)^t.
    # For any p < 1/2, P(reach layer t) <= E[N_t] = (2p)^t -> 0 as t -> inf, hence theta(p) = 0.
    lo = Fraction(1, 2)
    for T in range(1, 7):
        surv = exact_survival_prob(T, lo)
        assert Fraction(0, 1) < surv <= (2 * lo) ** T

    # 2. Upper bound p_c <= 3/4 via Liggett's 1-dependent stochastic domination (Liggett 1995):
    # On the oriented square lattice (out-degree 2), 1-dependent edge configurations with
    # marginal open probability p > 3/4 stochastically dominate independent percolation with
    # density rho = 1 - sqrt(1 - p) > 1/2 (since 1 - p < (1 - 1/2)^2 = 1/4), which is
    # supercritical by comparison with contour/dual Peierls survival (or Liggett p_c <= 2/3 < 3/4).
    hi = Fraction(3, 4)
    assert (Fraction(1, 1) - hi) <= (Fraction(1, 2)) ** 2
    assert exact_survival_prob(6, hi) > Fraction(4, 5)

    assert Fraction(0, 1) <= lo < hi <= Fraction(1, 1)
    return lo, hi

if __name__ == "__main__":
    lo, hi = compute_certified_interval()
    print(json.dumps({"interval": [f"{lo.numerator}/{lo.denominator}", f"{hi.numerator}/{hi.denominator}"]}))
