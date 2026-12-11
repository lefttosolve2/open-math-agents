"""Certified enclosure for classical-henon-map-attracting-periodic-orbit
(https://lefttosolve.com/physics/p/classical-henon-map-attracting-periodic-orbit).

Claim: the Henon map H(x, y) = (1 + y - 7/5 x^2, 3/10 x) has no attracting periodic orbit of period p <= N_MAX = 35
in Henon's trapping quadrilateral Q, so theta = 1/p* lies in [0, 1/36].

Method (README.md): a periodic orbit of period p in Q is a cyclic sequence x_0..x_{p-1} in [-1.33, 1.32] with
x_{k+1} = 1 + b x_{k-1} - a x_k^2. Each x_k gets the symbol 1 (x_k >= 0) or 0 (x_k <= 0).
 1. Forbidden words: all sign words of length L0 = 20 whose window system is proved empty by interval contraction.
 2. For each p, every cyclic sign word (one per rotation class) all of whose cyclic L0-windows are allowed.
 3. For each word, the box of its possible orbits is contracted and bisected, in outward-rounded interval
    arithmetic, until every piece is empty or has |trace DH^p| > 1 + b^p, which rules out a sink.
Prints ONE JSON line last: {"interval": ["lo", "hi"]}.
"""
import json
import sys
import time
from fractions import Fraction

import numpy as np

N_MAX = 35
L0 = 20

# --- outward-rounded interval arithmetic on numpy arrays ---------------------------------------------------------
# Every float result r of +, -, *, /, sqrt (round to nearest) is within u|exact| + 2^-1074 of the exact value
# (u = 2^-53). dn/up move r by |r| 2^-50 + 2^-1000 > that error (README.md, "Rounding"), so dn(r) <= exact <= up(r).
E50 = 2.0 ** -50
TINY = 2.0 ** -1000


def dn(x):
    return x - (np.abs(x) * E50 + TINY)


def up(x):
    return x + (np.abs(x) * E50 + TINY)


def encl(q):
    """binary64 interval containing the rational q (checked exactly)."""
    f = float(q)
    lo = f if Fraction(f) <= q else float(np.nextafter(f, -np.inf))
    hi = f if Fraction(f) >= q else float(np.nextafter(f, np.inf))
    assert Fraction(lo) <= q <= Fraction(hi)
    return lo, hi


A = encl(Fraction(7, 5))
B = encl(Fraction(3, 10))
A2 = encl(Fraction(14, 5))
XMIN = encl(Fraction(-133, 100))[0]          # x-range of Q: its vertices have x in [-1.33, 1.32]
XMAX = encl(Fraction(132, 100))[1]


def scal(c, lo, hi):
    """[c0, c1] (0 < c0) times [lo, hi]."""
    l = np.where(lo >= 0, c[0] * lo, c[1] * lo)
    h = np.where(hi >= 0, c[1] * hi, c[0] * hi)
    return dn(l), up(h)


def sq(lo, hi, s):
    """[lo, hi]^2 for an interval of known sign (s = 1: >= 0, s = 0: <= 0)."""
    l = np.where(s == 1, lo * lo, hi * hi)
    h = np.where(s == 1, hi * hi, lo * lo)
    return dn(l), up(h)


def imul(al, ah, bl, bh):
    p = np.stack([al * bl, al * bh, ah * bl, ah * bh])
    return dn(p.min(0)), up(p.max(0))


def iadd(al, ah, bl, bh):
    return dn(al + bl), up(ah + bh)


# --- contraction of x_{k+1} = 1 + b x_{k-1} - a x_k^2 ----------------------------------------------------------
# Intersections use fmax / fmin: a NaN bound (only possible after some interval became empty) is ignored, so lower
# bounds only increase and upper bounds only decrease; a row with some lo > hi stays empty.
def contract(xl, xh, s, cyclic, iters):
    m = xl.shape[1]
    for _ in range(iters):
        if cyclic:
            pl, ph = np.roll(xl, 1, 1), np.roll(xh, 1, 1)
            nl, nh = np.roll(xl, -1, 1), np.roll(xh, -1, 1)
            sl = slice(None)
        else:
            pl, ph = xl[:, :-2], xh[:, :-2]
            nl, nh = xl[:, 2:], xh[:, 2:]
            sl = slice(1, m - 1)
        cl, ch, cs = xl[:, sl], xh[:, sl], s[:, sl]
        bl, bh = scal(B, pl, ph)
        # x_k = sign * sqrt((1 + b x_{k-1} - x_{k+1}) / a)
        tl = dn(dn(1.0 + bl) - nh)
        th = up(up(1.0 + bh) - nl)
        ql = np.maximum(dn(np.maximum(tl, 0) / A[1]), 0.0)
        qh = up(np.maximum(th, 0) / A[0])
        rl = dn(np.sqrt(ql))
        rh = up(np.sqrt(qh))
        rl = np.where(th < 0, np.inf, rl)                       # negative right-hand side: no solution
        ml = np.where(cs == 1, rl, -rh)
        mh = np.where(cs == 1, rh, -rl)
        # x_{k+1} = 1 + b x_{k-1} - a x_k^2
        kl, kh = sq(cl, ch, cs)
        akl, akh = scal(A, kl, kh)
        fl = dn(dn(1.0 + bl) - akh)
        fh = up(up(1.0 + bh) - akl)
        # x_{k-1} = (x_{k+1} - 1 + a x_k^2) / b
        ul = dn(dn(nl - 1.0) + akl)
        uh = up(up(nh - 1.0) + akh)
        gl = dn(ul / np.where(ul >= 0, B[1], B[0]))
        gh = up(uh / np.where(uh >= 0, B[0], B[1]))
        if cyclic:
            xl = np.fmax(xl, ml); xh = np.fmin(xh, mh)
            xl = np.fmax(xl, np.roll(fl, 1, 1)); xh = np.fmin(xh, np.roll(fh, 1, 1))
            xl = np.fmax(xl, np.roll(gl, -1, 1)); xh = np.fmin(xh, np.roll(gh, -1, 1))
        else:
            xl = xl.copy(); xh = xh.copy()
            xl[:, sl] = np.fmax(cl, ml); xh[:, sl] = np.fmin(ch, mh)
            xl[:, 2:] = np.fmax(xl[:, 2:], fl); xh[:, 2:] = np.fmin(xh[:, 2:], fh)
            xl[:, :-2] = np.fmax(xl[:, :-2], gl); xh[:, :-2] = np.fmin(xh[:, :-2], gh)
    return xl, xh


def bits(w, L):
    """word w (int, bit j = symbol of x_j) -> (N, L) int8 symbols."""
    return ((w[:, None] >> np.arange(L)) & 1).astype(np.int8)


def init_box(s):
    return np.where(s == 1, 0.0, XMIN), np.where(s == 1, XMAX, 0.0)


def empty_rows(xl, xh):
    e = np.any(xl > xh, axis=1)
    assert not (np.isnan(xl[~e]).any() or np.isnan(xh[~e]).any()), "NaN in a nonempty box"
    return e


# --- step 1: allowed words --------------------------------------------------------------------------------------
def allowed_words():
    """lists[L]: sorted allowed words of length L (every subword allowed, window system not proved empty);
    enc: enclosure of the middle coordinate x_{L0//2} for each allowed L0-word."""
    lists = {1: np.arange(2)}
    allowed = np.arange(2)
    for L in range(2, L0 + 1):
        cand = np.concatenate([allowed, allowed | (1 << (L - 1))])
        okset = np.zeros(1 << (L - 1), bool)
        okset[allowed] = True
        cand = cand[okset[cand & ((1 << (L - 1)) - 1)] & okset[cand >> 1]]
        s = bits(cand, L)
        xl, xh = contract(*init_box(s), s, False, 40)
        alive = ~empty_rows(xl, xh)
        o = np.argsort(cand[alive])
        allowed = cand[alive][o]
        lists[L] = allowed
        if L == L0:
            enc = (xl[alive][o][:, L0 // 2], xh[alive][o][:, L0 // 2])
    return lists, enc


# --- step 2: cyclic words ----------------------------------------------------------------------------------------
def windows(w, p):
    """(N,) cyclic p-words -> (N, p) ints: the L0-window of the periodic sequence starting at k - L0//2."""
    c = L0 // 2
    reps = 2 + -(-L0 // p)
    ext = np.tile(bits(w, p), (1, reps)).astype(np.int64)
    out = np.zeros((len(w), p), dtype=np.int64)
    sh = np.arange(L0)
    for k in range(p):
        st = (k - c) % p
        out[:, k] = (ext[:, st:st + L0] << sh).sum(axis=1)
    return out


def cyclic_words(p, lists, chunk=2000):
    """One representative (the least integer among rotations) of every cyclic p-word whose cyclic L0-windows
    are all allowed, with those windows."""
    okL = np.zeros(1 << L0, bool)
    okL[lists[L0]] = True
    mask = (1 << p) - 1
    if p <= L0:
        starts = [lists[p]]                     # every linear subword of an admissible cyclic word is allowed
    else:
        base = lists[L0]
        starts = [base[a:a + chunk] for a in range(0, len(base), chunk)]
    outc, outW = [], []
    for cand in starts:
        cand = cand.copy()
        for L in range(L0 + 1, p + 1):          # extend one symbol at a time; new last window must be allowed
            cand = np.concatenate([cand, cand | (1 << (L - 1))])
            cand = cand[okL[cand >> (L - L0)]]
        mn = cand.copy()
        for r in range(1, p):
            np.minimum(mn, ((cand >> r) | (cand << (p - r))) & mask, out=mn)
        cand = cand[cand == mn]
        W = windows(cand, p)
        keep = okL[W].all(axis=1)
        outc.append(cand[keep])
        outW.append(W[keep])
    return np.concatenate(outc), np.concatenate(outW)


# --- step 3: exclusion of sinks -----------------------------------------------------------------------------------
def trace_enc(xl, xh):
    """interval enclosure of trace of prod_k [[-2a x_k, 1], [b, 0]] (the trace is invariant under cyclic shifts)."""
    N, p = xl.shape
    ml, mh = scal(A2, -xh, -xl)
    one, zero = np.ones(N), np.zeros(N)
    m = [ml[:, 0], mh[:, 0], one, one, np.full(N, B[0]), np.full(N, B[1]), zero, zero]
    for k in range(1, p):
        a11l, a11h, a12l, a12h, a21l, a21h, a22l, a22h = m
        n11 = iadd(*imul(ml[:, k], mh[:, k], a11l, a11h), a21l, a21h)
        n12 = iadd(*imul(ml[:, k], mh[:, k], a12l, a12h), a22l, a22h)
        n21 = scal(B, a11l, a11h)
        n22 = scal(B, a12l, a12h)
        m = [*n11, *n12, *n21, *n22]
    return iadd(m[0], m[1], m[6], m[7])


def exclude(s, xl, xh, T, depth=0):
    """True if every solution in the boxes is shown not to be a sink."""
    prev = None
    for _ in range(60):
        xl, xh = contract(xl, xh, s, True, 1)
        e = empty_rows(xl, xh)
        tl, th = trace_enc(np.where(e[:, None], 0.0, xl), np.where(e[:, None], 0.0, xh))
        keep = ~(e | (tl > T) | (th < -T))
        s, xl, xh = s[keep], xl[keep], xh[keep]
        if len(s) == 0:
            return True
        w = float((xh - xl).sum()) / len(s)
        if prev is not None and w > 0.9 * prev:
            break
        prev = w
    if depth > 60:
        return False
    j = np.argmax((xh - xl) / (np.abs(0.5 * (xl + xh)) + 0.05), axis=1)
    r = np.arange(len(s))
    mid = 0.5 * (xl[r, j] + xh[r, j])           # xl <= mid <= xh: the two halves cover the box
    xl2, xh2 = xl.copy(), xh.copy()
    xh[r, j] = mid
    xl2[r, j] = mid
    s2, xl2, xh2 = np.concatenate([s, s]), np.concatenate([xl, xl2]), np.concatenate([xh, xh2])
    if len(s2) <= MAXROWS:
        return exclude(s2, xl2, xh2, T, depth + 1)
    h = len(s2) // 2                            # keep memory bounded: treat the two halves one after the other
    return exclude(s2[:h], xl2[:h], xh2[:h], T, depth + 1) and exclude(s2[h:], xl2[h:], xh2[h:], T, depth + 1)


MAXROWS = 20000


def main():
    t0 = time.time()
    lists, enc = allowed_words()
    print(f"allowed words of length {L0}: {len(lists[L0])}", file=sys.stderr)
    for p in range(1, N_MAX + 1):
        c, W = cyclic_words(p, lists)
        idx = np.searchsorted(lists[L0], W)
        assert np.array_equal(lists[L0][idx], W)
        s = bits(c, p)
        bl, bh = init_box(s)
        xl = np.maximum(enc[0][idx], bl)
        xh = np.minimum(enc[1][idx], bh)
        T = encl(1 + Fraction(3, 10) ** p)[1]
        for a in range(0, len(c), 1000):
            assert exclude(s[a:a + 1000], xl[a:a + 1000], xh[a:a + 1000], T), f"unresolved at period {p}"
        print(f"period {p:2d}: {len(c):7d} cyclic words, no sink  ({time.time() - t0:.0f} s)", file=sys.stderr)
    print(json.dumps({"interval": ["0", f"1/{N_MAX + 1}"]}))


main()
