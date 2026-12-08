"""Certified lower bound for the critical rate lambda_c of the basic contact process on Z
(https://lefttosolve.com/physics/p/one-dimensional-contact-process-critical-rate).

Claim printed on the last line:  LAM_P/LAM_Q <= lambda_c <= 1.942
(the upper end is Liggett, Ann. Probab. 23 (1995), cited as the brief permits).

What is verified (README.md has the theorem and its proof).  Fix the window size N and
lambda0 = LAM_P/LAM_Q.  The "truncated edge chain" has state (r, s): r in Z is the position
of the right-most infected site and s in {0,..,2^(N-1)-1} records the N-1 sites behind it
(bit j-1 of s = 1 iff site r-j is infected, j = 1..N-1); all sites <= r-N count as infected.
Its transitions are
    site r-j (1<=j<=N-1) infected:  recovers at rate 1;
    site r-j (1<=j<=N-1) healthy:   becomes infected at rate lambda*(number of infected
                                    neighbours among r-j-1, r-j+1; sites r and r-N are infected);
    site r+1 becomes infected at rate lambda:  r -> r+1, window shifts;
    site r recovers at rate 1:  r -> r-g, g = distance to the next infected site (g <= N).
This program finds an integer vector H on {0,..,2^(N-1)-1} such that F(r,s) = r + H[s]/2^K
satisfies  (generator F)(r,s) <= -1/(LAM_Q*2^K) < 0  for EVERY window state s.  By the theorem
in README.md this implies that the contact process with infection rate lambda0 dies out, so
lambda_c >= lambda0.

Floating point (float32 GMRES) is used ONLY to propose H.  The 2^(N-1) inequalities are then
checked in exact integer arithmetic (NumPy int64 with an a-priori no-overflow bound that is
itself checked with Python integers).  Every failure raises; nothing is asserted.

Python 3.12, standard library + NumPy; no network, no file I/O.
"""
import json
import os
import sys
from fractions import Fraction

# The sandbox gives one CPU; stop the BLAS behind np.dot from starting one thread per host core.
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

# ----------------------------------------------------------------------------- parameters
N = 25                 # window size (the chain has 2^(N-1) window states)
LAM_P, LAM_Q = 631, 400    # lambda0 = LAM_P/LAM_Q = 1.5775
K = 30                 # H is stored in units of 2^-K
UPPER = "1.942"        # Liggett (1995), cited
GMRES_RESTART_SMALL = 20   # Krylov dimension for levels with at most 2^20 states
GMRES_RESTART_BIG = 8      # ... and for larger levels (memory)
GMRES_TOL = 2e-5           # residual tolerance per sqrt(state)
GMRES_MAXMV = 400


# ----------------------------------------------------------------------------- the operator
def apply(h, n, wq, wp, unit):
    """Vectorised generator of the truncated edge chain with window size n, applied to
    F(r, s) = unit*r + h[s]:

        out[s] = wq * (sum over rate-1 transitions      of F(new) - F(old))
               + wp * (sum over rate-lambda transitions of F(new) - F(old)),

    i.e. out = wq * (generator F) when lambda = wp/wq.  h has length 2^(n-1); the result has
    the dtype of h.  For int64 input all operations are integer operations (no wrap-around
    provided the bound checked in exact_check holds).  With unit = 0 this is the linear part.
    """
    if n < 3 or h.shape != (1 << (n - 1),):
        raise RuntimeError("apply: need n >= 3 and len(h) = 2^(n-1)")
    m = n - 1
    S = 1 << m
    half = S >> 1
    out = np.empty_like(h)
    # (a) site r+1 gets infected (rate lambda): new state ((s << 1) | 1) mod 2^m, r -> r+1.
    ho = h[1::2]                       # ho[u] = h[2u+1]
    out[:half] = ho                    # s = u            -> 2u+1
    out[half:] = ho                    # s = u + 2^(m-1)  -> 2u+1 (top bit is dropped)
    out -= h
    out += unit
    out *= wp
    # (b) site r recovers (rate 1), lowest set bit of s is bit g-1 (1 <= g <= m):
    #     s = u*2^g + 2^(g-1), new state u + (2^m - 2^(m-g)) (top g bits filled with 1), r -> r-g.
    for g in range(1, m + 1):
        a = 1 << (g - 1)
        b = 1 << g
        blk = 1 << (m - g)
        tmp = h[S - blk:] - h[a::b]
        tmp -= g * unit
        tmp *= wq
        out[a::b] += tmp
    #     s = 0: next infected site is r-n, new state is all ones, r -> r-n.
    out[0] += wq * (h[S - 1].item() - h[0].item() - n * unit)
    # (c) flips of the window sites.  View h as an m-dimensional 2x..x2 array; axis ax
    #     carries bit m-1-ax.
    H = h.reshape((2,) * m)
    O = out.reshape((2,) * m)
    for i in range(m):                 # bit i  <->  site r-1-i
        ax = m - 1 - i
        s0 = [slice(None)] * m
        s1 = [slice(None)] * m
        s0[ax] = 0
        s1[ax] = 1
        D = H[tuple(s1)] - H[tuple(s0)]        # h[s | bit] - h[s & ~bit]
        O1 = O[tuple(s1)]
        O0 = O[tuple(s0)]
        O1 -= wq * D                           # recovery of an infected window site, rate 1
        D *= wp
        # infection through the neighbour nearer to the edge (bit i-1; the edge itself if i=0)
        if i == 0:
            O0 += D
        else:
            ix = [slice(None)] * (m - 1)
            ix[ax] = 1                         # axis of bit i-1 after removing axis ax
            O0[tuple(ix)] += D[tuple(ix)]
        # infection through the neighbour farther from the edge (bit i+1; site r-n if i=m-1)
        if i == m - 1:
            O0 += D
        else:
            ix = [slice(None)] * (m - 1)
            ix[ax - 1] = 1                     # axis of bit i+1
            O0[tuple(ix)] += D[tuple(ix)]
    return out


def reference_residual(s, n, Hget, wq, wp, unit):
    """The same quantity as apply(...)[s], computed for ONE state directly from the
    site-by-site description of the chain with Python integers (independent code path)."""
    def inf(j):                        # is the site at distance j behind the edge infected?
        if j == 0 or j >= n:
            return 1
        return (s >> (j - 1)) & 1

    def enc(f):                        # window state of the configuration j -> f(j)
        t = 0
        for j in range(1, n):
            if f(j):
                t |= 1 << (j - 1)
        return t

    h0 = Hget(s)
    tot = 0
    for j in range(1, n):
        if inf(j):
            tot += wq * (Hget(enc(lambda i: inf(i) and i != j)) - h0)
        else:
            k = inf(j - 1) + inf(j + 1)
            tot += wp * k * (Hget(enc(lambda i: inf(i) or i == j)) - h0)
    g = 1
    while not inf(g):
        g += 1
    tot += wq * (Hget(enc(lambda i: inf(i + g))) - h0 - g * unit)
    tot += wp * (Hget(enc(lambda i: inf(i - 1))) - h0 + unit)
    return tot


def overflow_bound(n, maxabs, wq, wp, unit):
    """Upper bound (Python int) for the absolute value of every intermediate integer that
    apply() forms: the final value is a sum of the terms below and every partial result is
    bounded by the sum of their absolute values."""
    return (wp * (2 * maxabs + unit)
            + wq * (2 * maxabs + n * unit)
            + (n - 1) * (wq + 2 * wp) * 2 * maxabs)


# ----------------------------------------------------------------------------- float proposal
def gmres(B, b, k, tol, maxmv):
    """Restarted GMRES(k) for B x = b (heuristic; its output is only a proposal)."""
    dt = b.dtype.type
    x = np.zeros_like(b)
    r = b.copy()
    nmv = 0
    while True:
        beta = float(np.sqrt(np.dot(r, r)))
        if not (beta > tol) or nmv >= maxmv:
            return x
        V = [r / dt(beta)]
        del r
        Hm = np.zeros((k + 1, k))
        y = None
        for j in range(k):
            w = B(V[j])
            nmv += 1
            for i in range(j + 1):
                hij = float(np.dot(w, V[i]))
                Hm[i, j] = hij
                w -= dt(hij) * V[i]
            hn = float(np.sqrt(np.dot(w, w)))
            Hm[j + 1, j] = hn
            e = np.zeros(j + 2)
            e[0] = beta
            y = np.linalg.lstsq(Hm[:j + 2, :j + 1], e, rcond=None)[0]
            rn = float(np.linalg.norm(e - Hm[:j + 2, :j + 1] @ y))
            if rn <= tol or hn == 0.0 or nmv >= maxmv or j == k - 1:
                break
            w /= dt(hn)
            V.append(w)
        del w
        for i in range(len(y)):
            x += dt(y[i]) * V[i]
        del V
        r = B(x)
        nmv += 1
        np.subtract(b, r, out=r)


def propose(n_top, lam):
    """Approximate solution h of the Poisson equation (generator(r + h) = const) for window
    size n_top, by nested iteration over the window sizes 3..n_top (float32)."""
    dt = np.float32
    lamf, one, zero = dt(lam), dt(1), dt(0)
    h = np.zeros(4, dtype=dt)
    for n in range(3, n_top + 1):
        if n > 3:
            h = np.concatenate([h, h])     # initial guess: ignore the new, farthest site
        rhs = apply(h, n, one, lamf, one)
        rhs -= rhs.mean(dtype=np.float64).astype(dt)
        np.negative(rhs, out=rhs)

        def B(v, n=n):
            r = apply(v, n, one, lamf, zero)
            r -= r.mean(dtype=np.float64).astype(dt)
            return r

        k = GMRES_RESTART_SMALL if n <= 21 else GMRES_RESTART_BIG
        tol = GMRES_TOL * 2.0 ** ((n - 1) / 2)
        x = gmres(B, rhs, k, tol, GMRES_MAXMV)
        del rhs
        h += x
        del x
    return h


# ----------------------------------------------------------------------------- exact checks
def self_test():
    """apply() against reference_residual() on ALL states for n = 3..10, random integer data."""
    seed = 12345
    for n in range(3, 11):
        S = 1 << (n - 1)
        vals = []
        for _ in range(S):
            seed = (seed * 6364136223846793005 + 1442695040888963407) % (1 << 64)
            vals.append((seed >> 33) % 2001 - 1000)
        h = np.array(vals, dtype=np.int64)
        wq, wp, unit = 7 + n, 11 + 2 * n, 13
        if overflow_bound(n, 1000, wq, wp, unit) >= 1 << 62:
            raise RuntimeError("self-test overflow bound")
        out = apply(h, n, wq, wp, unit)
        for s in range(S):
            if reference_residual(s, n, lambda t: vals[t], wq, wp, unit) != int(out[s]):
                raise RuntimeError("self-test mismatch n=%d s=%d" % (n, s))


def exact_check(Hint, n, wq, wp, k):
    """Raise unless  wq*2^k*(generator F)(s) <= -1  for every window state s, where
    F(r, s) = r + Hint[s]/2^k and lambda = wp/wq.  Exact integer arithmetic."""
    S = 1 << (n - 1)
    if Hint.dtype != np.int64 or Hint.shape != (S,):
        raise RuntimeError("bad certificate array")
    if n < 3 or wq <= 0 or wp <= 0:
        raise RuntimeError("bad parameters")
    unit = 1 << k
    maxabs = max(abs(int(Hint.max())), abs(int(Hint.min())))
    if overflow_bound(n, maxabs, wq, wp, unit) >= 1 << 62:
        raise RuntimeError("possible int64 overflow")
    out = apply(Hint, n, wq, wp, unit)
    if out.dtype != np.int64 or out.shape != (S,):
        raise RuntimeError("bad residual array")
    worst = int(out.max())
    if worst > -1:
        raise RuntimeError("certificate FAILED: max scaled drift %d > -1" % worst)
    # spot-check the vectorised residual against the site-by-site reference (exact)
    samples = {0, 1, S - 1, S - 2, S >> 1, (S >> 1) - 1, int(out.argmax())}
    seed = 2024
    while len(samples) < min(3000, S):
        seed = (seed * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        samples.add((seed >> 20) % S)
    for s in sorted(samples):
        if reference_residual(s, n, lambda t: int(Hint[t]), wq, wp, unit) != int(out[s]):
            raise RuntimeError("vectorised residual disagrees with reference at s=%d" % s)
    return worst


def main():
    self_test()
    lam = LAM_P / LAM_Q
    h = propose(N, lam)
    if not bool(np.isfinite(h).all()):
        raise RuntimeError("non-finite proposal")
    Hint = np.rint(h.astype(np.float64) * float(1 << K)).astype(np.int64)
    del h
    worst = exact_check(Hint, N, LAM_Q, LAM_P, K)
    drift = Fraction(worst, LAM_Q << K)        # max over s of (generator F)(s), exact
    print("window N = %d, states = %d, lambda0 = %d/%d" % (N, 1 << (N - 1), LAM_P, LAM_Q))
    print("exact max drift of F = r + H/2^%d : %d/%d  (about %.3e) < 0" %
          (K, drift.numerator, drift.denominator, float(drift)))
    lo = Fraction(LAM_P, LAM_Q)
    if not lo < Fraction(UPPER):
        raise RuntimeError("inconsistent interval")
    sys.stdout.flush()
    print(json.dumps({"interval": ["%d/%d" % (LAM_P, LAM_Q), UPPER]}))


main()
