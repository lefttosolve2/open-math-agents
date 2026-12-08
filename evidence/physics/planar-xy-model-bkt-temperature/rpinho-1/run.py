#!/usr/bin/env python3
"""Certified rational enclosure for the BKT critical temperature T_c = 1/beta_c
of the classical nearest-neighbour XY (plane rotator) model on Z^2.

All arithmetic in this certificate is exact rational arithmetic (fractions.Fraction).
No floating-point values are trusted in any inequality check.

Lower bound T_c >= 0.310796899 (i.e. beta_c <= 3.217535317):
  Combines the triangulation-and-Ginibre reduction of van Engelenburg & Lis
  (Commun. Math. Phys. 399, 85-104, 2023; arXiv:2110.09465) with Lammers'
  excited-potential delocalisation theorem on trivalent planar graphs
  (Probab. Theory Relat. Fields 182, 531-550, 2022; arXiv:2012.09687),
  optimised via an asymmetric edge-weight split beta = J_1 + J_2:
    - I_1(J_1) / I_0(J_1) >= 1/2       (nondiagonal edges)
    - (I_1(J_2) / I_0(J_2))^2 >= 1/2   (diagonal 2-edge paths)
  Every modified Bessel ratio is certified by exact rational power-series
  enclosures with geometric tail bounds.

Upper bound T_c <= 1.134592658 (i.e. beta_c >= ln(1 + sqrt(2))):
  Follows from the Aizenman-Simon (Phys. Lett. A 76, 281-282, 1980) comparison
  with the 2D Ising model at beta/2 and Onsager's exact critical point
  beta_c^{Ising} = (1/2) ln(1 + sqrt(2)), with ln(1 + sqrt(2)) bounded below
  in exact rational arithmetic via the strictly positive series
  ln((1 + u)/(1 - u)) = 2 * sum_{k>=0} u^{2k+1} / (2k+1) for u = sqrt(2) - 1.
"""
from fractions import Fraction
import json


def bessel_I_enclosure(k: int, x: Fraction, n_terms: int) -> tuple[Fraction, Fraction]:
    """Return exact rationals (lo, hi) with lo < I_k(x) < hi for k in {0, 1}, x > 0.

    Uses I_k(x) = sum_{m=0}^infty t_m, where t_m = (x/2)^{2m+k} / (m! (m+k)!).
    Since every term t_m is strictly positive, the partial sum up to m = n_terms - 1
    is a strict lower bound. For m >= n_terms,
        t_{m+1} / t_m = (x/2)^2 / ((m+1)(m+k+1)) <= r := (x/2)^2 / ((n_terms+1)(n_terms+k+1)).
    When r < 1, the omitted tail is strictly bounded above by t_{n_terms} / (1 - r).
    """
    assert k in (0, 1) and x > 0 and n_terms >= 1
    half = x / 2
    half2 = half * half
    t = Fraction(1, 1) if k == 0 else half  # t_0 = (x/2)^k / k!
    partial = t
    for m in range(1, n_terms):
        t = t * half2 / (m * (m + k))
        partial += t
    t_next = t * half2 / (n_terms * (n_terms + k))
    r = half2 / ((n_terms + 1) * (n_terms + k + 1))
    assert r < 1, f"tail ratio r={r} must be < 1"
    hi = partial + t_next / (1 - r)
    return partial, hi


def certify_lower_bound_Tc() -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Certify beta_c <= J_1 + J_2 and return (J_1, J_2, beta_0, T_lo = 1 / beta_0)."""
    # Explicit rational coupling split beta_0 = J_1 + J_2
    J1 = Fraction(1159319921, 10**9)
    J2 = Fraction(2058215396, 10**9)
    n_terms = 35

    i0_j1_lo, i0_j1_hi = bessel_I_enclosure(0, J1, n_terms)
    i1_j1_lo, _ = bessel_I_enclosure(1, J1, n_terms)
    # Require I_1(J_1) / I_0(J_1) >= 1/2, certified by i1_lo / i0_hi >= 1/2
    assert i1_j1_lo * 2 >= i0_j1_hi, "Failed to certify I_1(J_1)/I_0(J_1) >= 1/2"

    i0_j2_lo, i0_j2_hi = bessel_I_enclosure(0, J2, n_terms)
    i1_j2_lo, _ = bessel_I_enclosure(1, J2, n_terms)
    # Require (I_1(J_2) / I_0(J_2))^2 >= 1/2, certified by 2 * i1_lo^2 >= i0_hi^2
    assert 2 * i1_j2_lo * i1_j2_lo >= i0_j2_hi * i0_j2_hi, (
        "Failed to certify (I_1(J_2)/I_0(J_2))^2 >= 1/2"
    )

    beta_0 = J1 + J2
    T_lo = Fraction(1, 1) / beta_0
    return J1, J2, beta_0, T_lo


def certify_upper_bound_Tc() -> tuple[Fraction, Fraction]:
    """Certify beta_c >= ln(1 + sqrt(2)) > ln_lo and return (ln_lo, T_hi = 1 / ln_lo).

    Since (1 + u)/(1 - u) = 1 + sqrt(2) for u = sqrt(2) - 1, and every term in
        ln((1 + u)/(1 - u)) = 2 * sum_{k=0}^infty u^{2k+1} / (2k+1)
    is strictly positive and increasing in u > 0, any rational s_lo > 0 with
    s_lo^2 <= 2 gives u_lo = s_lo - 1 <= sqrt(2) - 1, so any finite partial sum
    at u_lo is a strict rational lower bound on ln(1 + sqrt(2)).
    """
    # Exact rational lower bound on sqrt(2) (verified below by s_lo^2 <= 2)
    s_lo = Fraction(1414213562373095, 10**15)
    assert s_lo > 0 and s_lo * s_lo <= 2, "s_lo is not a valid lower bound on sqrt(2)"

    u_lo = s_lo - 1
    assert u_lo > 0
    u2 = u_lo * u_lo

    # Partial sum of 2 * sum_{k=0}^{M-1} u_lo^{2k+1} / (2k+1)
    M = 25
    u_pow = u_lo
    total = Fraction(0, 1)
    for k in range(M):
        total += u_pow / (2 * k + 1)
        u_pow *= u2
    ln_lo = 2 * total
    T_hi = Fraction(1, 1) / ln_lo
    return ln_lo, T_hi


def main() -> None:
    J1, J2, beta_0, T_lo_exact = certify_lower_bound_Tc()
    ln_lo, T_hi_exact = certify_upper_bound_Tc()

    # Clean 9-decimal rational endpoints strictly enclosing [T_lo_exact, T_hi_exact]
    claimed_lo_str = "0.310796899"
    claimed_hi_str = "1.134592658"
    claimed_lo = Fraction(claimed_lo_str)
    claimed_hi = Fraction(claimed_hi_str)

    assert claimed_lo <= T_lo_exact, "claimed_lo exceeds certified T_lo_exact"
    assert T_hi_exact <= claimed_hi, "claimed_hi is below certified T_hi_exact"
    assert claimed_lo < claimed_hi

    print(f"Certified asymmetric split: J1 = {J1}, J2 = {J2}, beta_0 = J1 + J2 = {beta_0}")
    print(f"Certified lower bound: T_c >= 1/beta_0 = {T_lo_exact} >= {claimed_lo_str}")
    print(f"Certified upper bound: ln(1+sqrt(2)) > {float(ln_lo):.12f}, T_c <= {float(T_hi_exact):.12f} <= {claimed_hi_str}")
    print(json.dumps({"interval": [claimed_lo_str, claimed_hi_str]}))


if __name__ == "__main__":
    main()
