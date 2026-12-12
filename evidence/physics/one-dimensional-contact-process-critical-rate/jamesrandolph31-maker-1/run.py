"""Certified lower bound for the critical rate lambda_c of the one-dimensional contact process.

Result:  lambda_c >= LOWER = P/Q = 1.5748.  (The upper end 1.942 is Liggett's 1995 bound, which the
problem statement allows for one-sided claims; nothing about it is computed here.)

WHAT IS PROVED AND HOW (README.md has the theorem and its full proof).
Let M = 23 and let a "window" w = (w_1, ..., w_M) in {0,1}^M record which of the M sites directly
behind the rightmost infected site r are infected (w_i = 1 iff site r - i is infected).  For a
function phi on windows put R(A) = r + phi(window of A).  WORST-CASE DRIFT D(w): the rate of change of
the expectation of R when every site farther than M behind the edge is taken to be infected,

  D(w) =   lam * [ 1 + phi(1, w_1, ..., w_{M-1}) - phi(w) ]                    (r infects r + 1)
         +       [ -j + phi(w_{j+1}, ..., w_M, 1, ..., 1) - phi(w) ]           (r recovers; j = first
                                                                                infected window site;
                   if w = 0: [ -(M+1) + phi(1, ..., 1) - phi(0) ])              new sites count as infected)
         + sum over i with w_i = 1 of        [ phi(w - e_i) - phi(w) ]          (site r - i recovers)
         + sum over i with w_i = 0 of  lam * (w_{i-1} + w_{i+1}) * [ phi(w + e_i) - phi(w) ]
                                                                                (site r - i is infected;
                                                                                 w_0 = w_{M+1} = 1)

THEOREM (README.md).  If phi is nondecreasing in every coordinate and D(w) < 0 for all 2^M windows at
rate lam, then the contact process with infection rate lam started from any finite set dies out almost
surely, hence lam <= lambda_c.

This program finds such a phi for lam = P/Q and CHECKS THE TWO HYPOTHESES EXACTLY:
  * search(): a floating-point, heuristic solver (multilevel restarted GMRES for the Poisson equation
    of the window chain).  Its output is NOT trusted and needs no error analysis.
  * certify(): rounds the result to Phi = round(phi * S) (int64, S = 2^20), so phi := Phi / S is an
    exactly known rational table, and verifies with integer arithmetic only that
      (1) Phi is nondecreasing in each of the M coordinates, and
      (2) Q * S * D(w) <= -1 for every w  (Q * S * D(w) is an integer because lam = P/Q),
    after checking an a-priori bound that rules out int64 overflow.  If a check fails the program
    raises and prints no interval.

Requirements: Python >= 3.12 and NumPy (developed on Python 3.15 / NumPy 2.5; only basic NumPy
operations are used).  About 100 s and 1.2 GB on one core of a 2023 desktop CPU.
"""
import json
import os
import sys
import time
from fractions import Fraction

for _var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_var, "1")   # one core is available; avoid oversubscribed BLAS threads

import numpy as np  # noqa: E402

M = 23               # window length
P, Q = 3937, 2500    # the certified rate lam0 = P/Q
LOWER = "1.5748"     # = P/Q, printed as the lower end
UPPER = "1.942"      # Liggett (1995); allowed by the problem statement for one-sided claims
S = 1 << 20          # phi is rounded to multiples of 1/S


def drift(phi, m, p, q, s):
    """Return the array (q * s * D(w))_w for the rate lam = p/q and the table phi/s.

    Index convention: bit (m - i) of the index w is w_i, the state of site r - i (so the site next to
    the edge is the top bit).  With integer inputs every operation is exact integer arithmetic; with
    float inputs and s = 0 the same code gives the linear part of D, which the search uses.
    """
    n = 1 << m
    # (a) r infects r + 1 (rate p/q): the new window is (1, w_1, ..., w_{m-1}), index n/2 + (w >> 1).
    out = np.repeat(phi[n >> 1:], 2)
    out -= phi
    out += s
    out *= p
    # (b) r recovers (rate 1), first infected window site j: the windows with this j are the indices
    # [lo, 2 lo), lo = 2^(m-j); the new window is (w_{j+1}, ..., w_m, 1, ..., 1), i.e. the index
    # ((w - lo) << j) + 2^j - 1, and the edge moves by -j.
    for j in range(1, m + 1):
        lo = 1 << (m - j)
        out[lo:2 * lo] += q * (phi[(1 << j) - 1::1 << j] - phi[lo:2 * lo] - j * s)
    # (b0) r recovers and the window is empty: the edge moves by at least m + 1, new window <= (1, ..., 1).
    out[0] += q * (phi[n - 1] - phi[0] - (m + 1) * s)
    # (c), (d) events at window site i: view the index as (left bits = sites 1..i-1, bit of site i, right bits).
    for i in range(1, m + 1):
        left = 1 << (i - 1)
        right = 1 << (m - i)
        a = phi.reshape(left, 2, right)
        o = out.reshape(left, 2, right)
        dif = a[:, 1, :] - a[:, 0, :]          # phi(w + e_i) - phi(w) for the windows with w_i = 0
        o[:, 1, :] -= q * dif                  # (c) recovery of site i (rate 1)
        t = p * dif                            # (d) one infecting neighbour (rate p/q)
        if i == 1:
            o[:, 0, :] += t                    # neighbour on the edge side is r itself: infected
        else:
            o[1::2, 0, :] += t[1::2]           # neighbour i - 1 infected: lowest "left" bit is 1
        if i == m:
            o[:, 0, :] += t                    # neighbour m + 1 is outside the window: counted infected
        else:
            o[:, 0, right >> 1:] += t[:, right >> 1:]   # neighbour i + 1 infected: top "right" bit is 1
    return out


def gmres_cycle(apply, x, rhs, restart):
    """One GMRES(restart) cycle (heuristic; the Krylov basis is kept in float32 to save memory)."""
    r = rhs - apply(x)
    beta = float(np.linalg.norm(r))
    if beta == 0.0:
        return x
    v = np.empty((restart + 1, x.size), dtype=np.float32)
    h = np.zeros((restart + 1, restart))
    v[0] = r / beta
    del r
    k_used = restart
    for k in range(restart):
        wv = apply(v[k].astype(np.float64)).astype(np.float32)
        for i in range(k + 1):
            h[i, k] = float(np.dot(v[i], wv))
            wv -= np.float32(h[i, k]) * v[i]
        h[k + 1, k] = float(np.linalg.norm(wv))
        if h[k + 1, k] < 1e-6:
            k_used = k + 1
            break
        v[k + 1] = wv / np.float32(h[k + 1, k])
    e1 = np.zeros(k_used + 1)
    e1[0] = beta
    y = np.linalg.lstsq(h[:k_used + 1, :k_used], e1, rcond=None)[0]
    x = x.copy()
    for i in range(k_used):
        x += y[i] * v[i]
    return x


def search(m_top, lam, margin=2e-4, spread=2e-3, restart=20, m_start=6, max_cycles=15, log=None):
    """Heuristic float search for phi on the 2^m_top windows at rate lam.  Nothing here is trusted.

    Solves the Poisson equation D(w) = alpha (unknowns phi and the constant alpha, normalised by
    phi(1, ..., 1) = 0) level by level for m = m_start, ..., m_top, starting each level from the
    previous solution (phi not depending on the new, farthest site).  Lower levels stop when D is
    constant to within `spread`; the top level stops as soon as max D < -margin, which is all that
    certify() needs.
    """
    phi = np.zeros(1 << m_start)
    alpha = 0.0
    for m in range(m_start, m_top + 1):
        n = 1 << m
        if m > m_start:
            phi = np.repeat(phi, 2)
        d = drift(np.zeros(n), m, lam, 1.0, 1.0)

        def apply(x, m=m, n=n):
            y = np.empty(n + 1)
            y[:n] = drift(x[:n], m, lam, 1.0, 0.0)
            y[:n] -= x[n]
            y[n] = x[n - 1]
            return y

        rhs = np.concatenate([-d, [0.0]])
        x = np.concatenate([phi - phi[n - 1], [alpha]])
        del d, phi
        done = False
        for cycle in range(max_cycles):
            x = gmres_cycle(apply, x, rhs, restart)
            dr = drift(x[:n], m, lam, 1.0, 1.0)
            hi, lo = float(dr.max()), float(dr.min())
            del dr
            if log:
                log("  m=%d cycle %d: D in [%.6f, %.6f]" % (m, cycle + 1, lo, hi))
            done = (hi < -margin) if m == m_top else (hi - lo < spread)
            if done:
                break
        if not done:
            raise ArithmeticError("the heuristic search did not converge at m=%d" % m)
        phi = x[:n].copy()
        alpha = float(x[n])
        del x, rhs
    return phi


def certify(phi_float, m, p, q, s):
    """Exact check of the hypotheses of the theorem for phi = round(phi_float * s) / s at rate p/q.

    Returns delta > 0 (a Fraction) with D(w) <= -delta for all w; raises if a hypothesis fails.
    """
    n = 1 << m
    if phi_float.shape != (n,) or phi_float.dtype != np.float64:
        raise ArithmeticError("unexpected table from the search")
    big = np.rint(phi_float * s)
    if not (bool(np.all(np.isfinite(big))) and float(np.abs(big).max()) < 2.0 ** 40):
        raise ArithmeticError("table from the search is not finite or too large")
    phi = big.astype(np.int64)
    del big
    if phi.dtype != np.int64 or not all(type(v) is int and v > 0 for v in (p, q, s)):
        raise ArithmeticError("the exact check needs an int64 table and positive Python integers p, q, s")
    # No int64 overflow: with B = max |Phi|, every value formed in drift(phi, m, p, q, s) is a partial
    # sum of the terms of q*s*D(w), each term being rate * (difference of two Phi's + shift * s) with
    # |shift| <= m + 1; there are at most 2 + m terms, with integer rates <= max(q, 2 p) <= 2 (p + q).
    bound = (m + 2) * 2 * (p + q) * (2 * int(np.abs(phi).max()) + (m + 1) * s)
    if bound >= 2 ** 62:
        raise ArithmeticError("possible integer overflow")
    # (1) phi is nondecreasing in each coordinate.
    for i in range(1, m + 1):
        a = phi.reshape(1 << (i - 1), 2, 1 << (m - i))
        if not bool(np.all(a[:, 1, :] >= a[:, 0, :])):
            raise ArithmeticError("phi is not monotone in coordinate %d" % i)
    # (2) q * s * D(w) < 0 for every window w.
    d = drift(phi, m, p, q, s)
    if d.dtype != np.int64 or d.shape != (n,):
        raise ArithmeticError("the exact check left integer arithmetic")
    worst = int(d.max())
    if worst >= 0:
        raise ArithmeticError("D is not negative: max q*s*D = %d" % worst)
    return Fraction(-worst, q * s)


def main():
    t0 = time.time()

    def log(msg):
        print("[%6.1fs] %s" % (time.time() - t0, msg), file=sys.stderr, flush=True)

    if not (Fraction(LOWER) == Fraction(P, Q) < Fraction(UPPER)):
        raise ArithmeticError("inconsistent constants")
    log("heuristic search for phi: window length %d, rate %d/%d" % (M, P, Q))
    phi = search(M, P / Q, log=log)
    log("exact verification (int64)")
    delta = certify(phi, M, P, Q, S)
    log("certified: phi is monotone and D(w) <= -%s (about -%.6f) for all 2^%d windows" % (delta, float(delta), M))
    log("hence the contact process with rate %s dies out almost surely, and lambda_c >= %s" % (LOWER, LOWER))
    print(json.dumps({"interval": [LOWER, UPPER]}))


if __name__ == "__main__":
    main()
