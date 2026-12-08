"""Certified lower bound for 2D oriented bond percolation on the square lattice.

Problem: https://lefttosolve.com/physics/p/oriented-bond-percolation-threshold-square-lattice

Proves p_c >= 319/500 (= 0.638), yielding the certified enclosure [319/500, 1],
using a finite-state dominating right-edge Markov chain on 2^K states (K = 18)
and exact integer certification of a Lyapunov / Poisson inequality:
    max_s (mu(s) + (P h)(s) - h(s)) < 0.

Floating-point relative value iteration is used only to propose an integer
witness vector h_int; the inequality is then verified in 100% exact
arbitrary-precision integer arithmetic, and the factored exact operator is
self-tested against an independent brute-force Fraction implementation for
K = 0, 1, 2, 3, 4.

Pure Python 3.12+ standard library; no network; ~100-130 s, ~220 MB RAM.
"""

from fractions import Fraction
import json
import sys
import time


P_NUM = 319
P_DEN = 500
K_TARGET = 18
H_SCALE = 10**6


def brute_P_and_mu(K, p_frac):
    """Independent brute-force reference for small K using exact Fraction."""
    q = 1 - p_frac
    q2 = q * q
    p2 = 1 - q2
    pd = (Fraction(1), q, q2)
    pw = (Fraction(0), p_frac, p2)
    N = 1 << K
    P = [[Fraction(0)] * N for _ in range(N)]
    mu = [Fraction(0)] * N

    tail_dist = [Fraction(1)]
    for _ in range(K):
        tail_dist = [x * q2 for x in tail_dist] + [x * p2 for x in tail_dist]

    for s in range(N):
        def wet(j):
            if j == 0 or j > K:
                return 1
            return (s >> (j - 1)) & 1

        c = [1] + [wet(m - 1) + wet(m) for m in range(1, 2 * K + 3)]
        prob_ge = Fraction(1)
        exp_M = Fraction(0)
        for M in range(K + 2):
            p_M = prob_ge * pw[c[M]]
            if p_M:
                dist = [p_M]
                for b in range(K):
                    cb = c[M + 1 + b]
                    dist = [x * pd[cb] for x in dist] + [x * pw[cb] for x in dist]
                for sp in range(N):
                    P[s][sp] += dist[sp]
            prob_ge *= pd[c[M]]
            exp_M += prob_ge
        exp_M += prob_ge * q2 / p2
        mu[s] = 1 - 2 * exp_M
        for sp in range(N):
            P[s][sp] += prob_ge * tail_dist[sp]
    return P, mu


def compute_mu_float(K, p):
    """Floating-point drift vector mu[s] = E[Delta | s] (witness search only)."""
    q = 1.0 - p
    q2 = q * q
    p_dry = (1.0, q, q2)
    N = 1 << K
    mu = [0.0] * N
    tail_factor = q2 / (1.0 - q2)
    for s in range(N):
        prob_ge = q
        exp_M = q
        prev = 1
        x = s
        for _ in range(K):
            curr = x & 1
            x >>= 1
            prob_ge *= p_dry[prev + curr]
            exp_M += prob_ge
            prev = curr
        prob_ge *= p_dry[prev + 1]
        exp_M += prob_ge
        exp_M += prob_ge * tail_factor
        mu[s] = 1.0 - 2.0 * exp_M
    return mu


def apply_P_float(v, K, p):
    """Floating-point matrix-vector product (P v) in O(K * 2^K) (witness search only)."""
    q = 1.0 - p
    q2 = q * q
    p1 = p
    p2 = 1.0 - q2
    pd = (1.0, q, q2)
    pw = (0.0, p1, p2)
    N = 1 << K

    tail_v = [v]
    cur = v
    for _ in range(K):
        half = len(cur) >> 1
        nxt = [cur[i] * q2 + cur[i + half] * p2 for i in range(half)]
        tail_v.append(nxt)
        cur = nxt
    tail_scalar = tail_v[K][0]

    if K == 0:
        f0 = [v[0]]
    elif K == 1:
        f0 = [v[0] * q + v[1] * p1, v[0] * q2 + v[1] * p2]
    else:
        half = 1 << (K - 1)
        w0 = v[:half]
        w1 = [v[i] * q + v[i + half] * p1 for i in range(half)]
        w2 = [v[i] * q2 + v[i + half] * p2 for i in range(half)]
        dp = w0 + w1 + w1 + w2
        size = 1 << (K + 1)
        for m in range(K - 1, 1, -1):
            new_dp = [0.0] * size
            sn = 1 << (m - 1)
            so = 1 << m
            bs = so << 1
            for hi in range(0, size, bs):
                b0 = hi
                b0s = b0 + sn
                new_dp[b0:b0s] = dp[b0:b0s]
                for lo in range(sn):
                    new_dp[b0s + lo] = dp[b0 + lo] * q + dp[b0s + lo] * p1
                b1 = hi + so
                b1s = b1 + sn
                for lo in range(sn):
                    v0 = dp[b1 + lo]
                    v1 = dp[b1s + lo]
                    new_dp[b1 + lo] = v0 * q + v1 * p1
                    new_dp[b1s + lo] = v0 * q2 + v1 * p2
            dp = new_dp
        f0 = [0.0] * N
        for s in range(0, N, 2):
            idx = s << 1
            f0[s] = dp[idx] * q + dp[idx + 1] * p1
            f0[s + 1] = dp[idx + 2] * q2 + dp[idx + 3] * p2

    f_M = [None] * (K + 2)
    f_M[0] = f0
    f_M[K + 1] = [tail_scalar]
    for M in range(1, K + 1):
        L = K + 1 - M
        dp = tail_v[M - 1]
        half = 1 << (L - 1)
        size = 1 << L
        new_dp = [0.0] * size
        for lo in range(half):
            v0 = dp[lo]
            v1 = dp[lo + half]
            new_dp[lo] = v0 * q + v1 * p1
            new_dp[lo + half] = v0 * q2 + v1 * p2
        dp = new_dp
        for pos in range(L - 2, -1, -1):
            new_dp = [0.0] * size
            sn = 1 << pos
            so = 1 << (pos + 1)
            bs = so << 1
            for hi in range(0, size, bs):
                b0 = hi
                b0s = b0 + sn
                new_dp[b0:b0s] = dp[b0:b0s]
                for lo in range(sn):
                    new_dp[b0s + lo] = dp[b0 + lo] * q + dp[b0s + lo] * p1
                b1 = hi + so
                b1s = b1 + sn
                for lo in range(sn):
                    v0 = dp[b1 + lo]
                    v1 = dp[b1s + lo]
                    new_dp[b1 + lo] = v0 * q + v1 * p1
                    new_dp[b1s + lo] = v0 * q2 + v1 * p2
            dp = new_dp
        f_M[M] = dp

    res = [0.0] * N
    for s in range(N):
        acc = p1 * f0[s]
        prob_ge = q
        prev = 1
        x = s
        for M in range(1, K + 1):
            curr = x & 1
            c = prev + curr
            if c:
                acc += prob_ge * pw[c] * f_M[M][x]
            prob_ge *= pd[c]
            prev = curr
            x >>= 1
        acc += prob_ge * tail_scalar
        res[s] = acc
    return res


def compute_mu_exact(K, p_num, p_den):
    """Exact integer drift vector: mu[s] = mu_num[s] / mu_den.

    With D2 = p_den^2, qN = p_den - p_num, q1 = qN * p_den, q2 = qN^2,
    p2 = D2 - q2, we have mu_den = D2^(K+2) * p2.
    """
    D2 = p_den * p_den
    qN = p_den - p_num
    q1 = qN * p_den
    q2 = qN * qN
    p2 = D2 - q2
    pd = (D2, q1, q2)
    N = 1 << K

    pow_D2 = [1] * (K + 3)
    for i in range(1, K + 3):
        pow_D2[i] = pow_D2[i - 1] * D2

    mu_den = pow_D2[K + 2] * p2
    mu_num = [0] * N
    for s in range(N):
        prob_ge = q1
        exp_M_num = prob_ge * pow_D2[K + 1]
        prev = 1
        x = s
        for m in range(2, K + 2):
            curr = x & 1
            x >>= 1
            prob_ge *= pd[prev + curr]
            exp_M_num += prob_ge * pow_D2[K + 2 - m]
            prev = curr
        prob_ge *= pd[prev + 1]
        exp_M_num += prob_ge
        total_exp_M_num = exp_M_num * p2 + prob_ge * q2
        mu_num[s] = mu_den - 2 * total_exp_M_num
    return mu_num, mu_den


def apply_P_exact(v_int, K, p_num, p_den):
    """Exact integer matrix-vector product: (P v_int)[s] = res_num[s] / res_den.

    Every single-site integration step multiplies the denominator by D2 = p_den^2,
    so res_den = D2^(2K+1).
    """
    D2 = p_den * p_den
    qN = p_den - p_num
    p1 = p_num * p_den
    q1 = qN * p_den
    q2 = qN * qN
    p2 = D2 - q2
    pd = (D2, q1, q2)
    pw = (0, p1, p2)
    N = 1 << K

    pow_D2 = [1] * (K + 3)
    for i in range(1, K + 3):
        pow_D2[i] = pow_D2[i - 1] * D2

    tail_v = [v_int]
    cur = v_int
    for _ in range(K):
        half = len(cur) >> 1
        nxt = [cur[i] * q2 + cur[i + half] * p2 for i in range(half)]
        tail_v.append(nxt)
        cur = nxt
    tail_scalar = tail_v[K][0]

    if K == 0:
        f0 = [v_int[0]]
    elif K == 1:
        f0 = [v_int[0] * q1 + v_int[1] * p1, v_int[0] * q2 + v_int[1] * p2]
    else:
        half = 1 << (K - 1)
        w0 = [v_int[i] * D2 for i in range(half)]
        w1 = [v_int[i] * q1 + v_int[i + half] * p1 for i in range(half)]
        w2 = [v_int[i] * q2 + v_int[i + half] * p2 for i in range(half)]
        dp = w0 + w1 + w1 + w2
        size = 1 << (K + 1)
        for m in range(K - 1, 1, -1):
            new_dp = [0] * size
            sn = 1 << (m - 1)
            so = 1 << m
            bs = so << 1
            for hi in range(0, size, bs):
                b0 = hi
                b0s = b0 + sn
                for lo in range(sn):
                    v0 = dp[b0 + lo]
                    v1 = dp[b0s + lo]
                    new_dp[b0 + lo] = v0 * D2
                    new_dp[b0s + lo] = v0 * q1 + v1 * p1
                b1 = hi + so
                b1s = b1 + sn
                for lo in range(sn):
                    v0 = dp[b1 + lo]
                    v1 = dp[b1s + lo]
                    new_dp[b1 + lo] = v0 * q1 + v1 * p1
                    new_dp[b1s + lo] = v0 * q2 + v1 * p2
            dp = new_dp
        f0 = [0] * N
        for s in range(0, N, 2):
            idx = s << 1
            f0[s] = dp[idx] * q1 + dp[idx + 1] * p1
            f0[s + 1] = dp[idx + 2] * q2 + dp[idx + 3] * p2

    f_M = [None] * (K + 2)
    f_M[0] = f0
    f_M[K + 1] = [tail_scalar]
    for M in range(1, K + 1):
        L = K + 1 - M
        dp = tail_v[M - 1]
        half = 1 << (L - 1)
        size = 1 << L
        new_dp = [0] * size
        for lo in range(half):
            v0 = dp[lo]
            v1 = dp[lo + half]
            new_dp[lo] = v0 * q1 + v1 * p1
            new_dp[lo + half] = v0 * q2 + v1 * p2
        dp = new_dp
        for pos in range(L - 2, -1, -1):
            new_dp = [0] * size
            sn = 1 << pos
            so = 1 << (pos + 1)
            bs = so << 1
            for hi in range(0, size, bs):
                b0 = hi
                b0s = b0 + sn
                for lo in range(sn):
                    v0 = dp[b0 + lo]
                    v1 = dp[b0s + lo]
                    new_dp[b0 + lo] = v0 * D2
                    new_dp[b0s + lo] = v0 * q1 + v1 * p1
                b1 = hi + so
                b1s = b1 + sn
                for lo in range(sn):
                    v0 = dp[b1 + lo]
                    v1 = dp[b1s + lo]
                    new_dp[b1 + lo] = v0 * q1 + v1 * p1
                    new_dp[b1s + lo] = v0 * q2 + v1 * p2
            dp = new_dp
        f_M[M] = dp

    res_den = pow_D2[K] * pow_D2[K + 1]
    res_num = [0] * N
    for s in range(N):
        acc = p1 * f0[s] * pow_D2[K]
        prob_ge = q1
        prev = 1
        x = s
        for M in range(1, K + 1):
            curr = x & 1
            c = prev + curr
            if c:
                acc += prob_ge * pw[c] * f_M[M][x] * pow_D2[K - M]
            prob_ge *= pd[c]
            prev = curr
            x >>= 1
        acc += prob_ge * tail_scalar
        res_num[s] = acc
    return res_num, res_den


def self_test_exact_operator(p_num, p_den):
    """Cross-check exact factored operator against brute-force Fraction for K=0..4."""
    p_frac = Fraction(p_num, p_den)
    for K in range(5):
        P_ref, mu_ref = brute_P_and_mu(K, p_frac)
        mu_num, mu_den = compute_mu_exact(K, p_num, p_den)
        N = 1 << K
        for s in range(N):
            if Fraction(mu_num[s], mu_den) != mu_ref[s]:
                raise RuntimeError(f"mu mismatch at K={K}, s={s}")
        v_int = [(37 * i * i - 19 * i + 7) % 1009 - 500 for i in range(N)]
        res_num, res_den = apply_P_exact(v_int, K, p_num, p_den)
        for s in range(N):
            ref_val = sum(P_ref[s][sp] * v_int[sp] for sp in range(N))
            if Fraction(res_num[s], res_den) != ref_val:
                raise RuntimeError(f"P*v mismatch at K={K}, s={s}")


def find_witness_h(K_target, p_float):
    """Find a candidate potential vector h via multigrid relative value iteration."""
    h = [0.0]
    for K in range(1, K_target + 1):
        h = h + h  # Prolongate from K-1 to K (ignore bit K-1)
        mu = compute_mu_float(K, p_float)
        N = 1 << K
        if K < K_target - 2:
            max_it = 25
        elif K < K_target:
            max_it = 35
        else:
            max_it = 120
        gmin = gmax = 0.0
        for it in range(1, max_it + 1):
            Ph = apply_P_float(h, K, p_float)
            g = [mu[s] + Ph[s] - h[s] for s in range(N)]
            gmin, gmax = min(g), max(g)
            ref = mu[0] + Ph[0]
            h = [mu[s] + Ph[s] - ref for s in range(N)]
            if K == K_target and gmax < -1e-4:
                print(
                    f"K={K}: float witness found at iter {it} (drift in [{gmin:.6f}, {gmax:.6f}])",
                    file=sys.stderr,
                    flush=True,
                )
                return h
        if K >= K_target - 3:
            print(
                f"K={K}: warm-start done ({max_it} iters, drift in [{gmin:.6f}, {gmax:.6f}])",
                file=sys.stderr,
                flush=True,
            )
    return h


def certify_lower_bound(K, p_num, p_den, h_int, h_scale):
    """Verify max_s (mu(s) + (P h)(s) - h(s)) < 0 in exact integer arithmetic."""
    mu_num, mu_den = compute_mu_exact(K, p_num, p_den)
    Ph_num, Ph_den = apply_P_exact(h_int, K, p_num, p_den)

    D2 = p_den * p_den
    qN = p_den - p_num
    p2 = D2 - qN * qN
    pow_diff = D2 ** (K - 1)
    if Ph_den * p2 != mu_den * pow_diff:
        raise RuntimeError("Denominator consistency check failed")

    max_lhs = None
    for s in range(1 << K):
        lhs = mu_num[s] * h_scale * pow_diff + (Ph_num[s] - h_int[s] * Ph_den) * p2
        if max_lhs is None or lhs > max_lhs:
            max_lhs = lhs

    if max_lhs >= 0:
        raise RuntimeError(f"Certification failed: max_lhs = {max_lhs} >= 0")

    common_den = h_scale * Ph_den * p2
    return max_lhs, common_den


def enclosure():
    """Return (lo, hi), exact rationals with lo <= p_c <= hi."""
    t0 = time.time()
    self_test_exact_operator(P_NUM, P_DEN)
    print(
        f"Self-test passed for K=0..4 ({time.time() - t0:.2f}s)",
        file=sys.stderr,
        flush=True,
    )

    h_float = find_witness_h(K_TARGET, P_NUM / P_DEN)
    h_int = [round(x * H_SCALE) for x in h_float]

    t1 = time.time()
    max_lhs, common_den = certify_lower_bound(K_TARGET, P_NUM, P_DEN, h_int, H_SCALE)
    print(
        f"Exact integer certification PASSED for K={K_TARGET}, p={P_NUM}/{P_DEN}: "
        f"max_drift <= {max_lhs / common_den:.8f} < 0 "
        f"(verify {time.time() - t1:.2f}s, total {time.time() - t0:.2f}s)",
        file=sys.stderr,
        flush=True,
    )
    return Fraction(P_NUM, P_DEN), Fraction(1, 1)


if __name__ == "__main__":
    lo, hi = enclosure()
    print(json.dumps({"interval": [str(Fraction(lo)), str(Fraction(hi))]}))
