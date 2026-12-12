"""Certified lower bound for the bond percolation threshold of Z^3 (memory 11).

Problem: https://lefttosolve.com/physics/p/cubic-lattice-bond-percolation-threshold

The program proves  p_c^bond(Z^3) >= P/Q  by showing that at p = P/Q the
probability that the origin is joined to distance n tends to 0.  README.md has
the proof; the comments below name its parts.

Structure
  1. generate()   builds the transfer matrix T of a finite-memory weighted walk:
                  states are self-avoiding windows of L steps (up to the 8 sign
                  changes of the coordinates); a transition appends one step and
                  has weight  p * q^c * (1-p^2)^e  with integers c >= 0 and e
                  (e may be negative) determined by the rules A, B, C of the README.
  2. candidate()  floating point (NumPy) power iteration, used ONLY to guess a
                  positive vector x.
  3. verify()     exact integer check that (T x)(s) < x(s) for every state s.
Nothing computed in floating point is trusted: if the guess is bad, verify()
raises and no interval is printed.

Compared with the earlier memory-10 program of this series (futurum-dev-1) there are
three changes: the memory is L = 11; shortcut pairs of separation 6 are used besides
separation 4 (so K = 6); and an earlier star time blocks a pair only if it would
itself form a pair (function blocks).  The README proves the lemmas for these rules.

Python 3.12, standard library + NumPy.  No input, no files, no network.
"""
import json
from array import array

import numpy as np

# ----------------------------------------------------------------------------
# Parameters
# ----------------------------------------------------------------------------
P, Q = 2237, 10000       # p = P/Q, the claimed lower bound
L = 11                   # memory: a state is the last L steps (L+1 vertices)
SHORTCUTS = (4, 6)       # separations t-s of the shortcut pairs that are used
K = 6                    # look-back of the pairing rule B (must be >= largest pair separation)
ITERS = 120              # power iterations for the (untrusted) guess
UPPER = "3473/10000"     # cited: p_c <= 2 sin(pi/18) = 0.34729... (Yu-Wierman 2021)

BLOCK = 1 << 20          # work is done in pieces of this size (memory only; no effect on results)

B = 64                                    # vertices (x,y,z) are coded as x + B*y + B*B*z
OFF = (1, -1, B, -B, B * B, -B * B)       # direction d: axis d>>1, sign bit d&1


def pair_type_ok(sep, axis_second, axis_first):
    """Is 'not both edges open' a necessary condition (README, Lemma 2)?

    sep in SHORTCUTS (4 or 6): the two edges form a shortcut of length 2 for a path
             piece of length sep.
    sep = 2: the two edges form the other half of a unit square (corner swap); the
             swapped path is lexicographically smaller iff the axis of the second
             step of the corner is smaller than the axis of its first step.
    """
    return sep in SHORTCUTS or (sep == 2 and axis_second < axis_first)


def blocks(sep, axis_second, axis_first):
    """Does an earlier star time y of the same centre block the pair that starts at the
    star time s = y + sep?  Yes iff (y, s) is itself a pair by type (README, rules B, C).
    The axes are those of the steps y+2 and y+1 (used only when sep = 2)."""
    return pair_type_ok(sep, axis_second, axis_first)


def transition_exponents(steps, u, pos, d, Lw):
    """Exponents (c, e) of the transition 'window (steps,u) -> append direction d'.

    u[0..Lw] are the window vertices (u[Lw] is the head), pos maps vertex -> index,
    steps[k] is the direction from u[k] to u[k+1].  The new vertex v = u[Lw] + OFF[d]
    gets index Lw+1.  The caller guarantees v is not in the window.
    """
    v = u[Lw] + OFF[d]
    Tv = []          # indices k < Lw of window vertices adjacent to v   (rule A: chords)
    W = []           # neighbours of v that are not window vertices      (candidate centres)
    for o in OFF:
        x = v + o
        k = pos.get(x)
        if k is None:
            W.append(x)
        elif k != Lw:
            Tv.append(k)
    Tv.sort()
    c = len(Tv)
    # Rule C (refunds): v is now known to be a path vertex.  Every pair with centre v
    # that rule B may have charged earlier, and whose two edges both end at window
    # vertices (so each is a chord charged now, or the path edge head-v), is refunded.
    r = 0
    star = Tv + [Lw]                     # all window vertices adjacent to v (the head included)
    for i in range(len(star) - 1):
        s1 = star[i]
        t1 = star[i + 1]
        if pair_type_ok(t1 - s1, steps[t1 - 1] >> 1, steps[s1] >> 1):
            seen_blocker = False
            for k in star[:i]:           # visible star times k < s1
                if k >= s1 - K and blocks(s1 - k, steps[k + 1] >> 1, steps[k] >> 1):
                    seen_blocker = True
            if not seen_blocker:
                r += 1
    # Rule B (pairs): for every neighbour w of v outside the window.
    m = 0
    for w in W:
        Tw = []
        for o in OFF:
            k = pos.get(w + o)
            if k is not None:
                Tw.append(k)
        if not Tw:
            continue
        Tw.sort()
        s = Tw[-1]                        # latest earlier window vertex adjacent to w
        if s - K < 0:                     # look-back interval not fully visible: no charge
            continue
        if not pair_type_ok(Lw + 1 - s, d >> 1, steps[s] >> 1):
            continue
        blocked = False
        for k in Tw[:-1]:                 # star times k < s
            if k >= s - K and blocks(s - k, steps[k + 1] >> 1, steps[k] >> 1):
                blocked = True
        if not blocked:
            m += 1
    return c, m - r


def sign_canonical_code(seq):
    """Base-6 code of the step sequence after flipping coordinate signs so that the
    first step along every axis is positive."""
    code = 0
    used = 0
    flip = 0
    for dd in seq:
        a = dd >> 1
        if not (used >> a) & 1:
            used |= 1 << a
            if dd & 1:
                flip |= 1 << a
        if (flip >> a) & 1:
            dd ^= 1
        code = code * 6 + dd
    return code


def generate(Lw):
    """All sign-canonical self-avoiding windows of Lw steps and their transitions.

    Returns (n, src, dst, cs, es): state i is the i-th window in the order of
    enumeration; transition j goes from state src[j] to state dst[j] with exponents
    (cs[j], es[j]).  src is non-decreasing (the transitions of a state are contiguous).

    A state is identified by its base-6 code (first step most significant).  The
    search tries the directions in increasing order, so the codes come out strictly
    increasing; this is checked, and the target of a transition is then found by
    binary search of its code, with the hit checked for equality.
    """
    codes = array("q")        # code of state i
    src = array("i")          # per transition: source state
    dcode = array("q")        # per transition: code of the target state
    cs = array("b")           # per transition: exponent c
    es = array("b")           # per transition: exponent e

    def rec(steps, verts, pos, used):
        k = len(steps)
        if k == Lw:
            if len(pos) != Lw + 1:
                raise RuntimeError("state is not self-avoiding")
            code = 0
            for d in steps:
                code = code * 6 + d
            i = len(codes)
            codes.append(code)
            tail = steps[1:]
            head = verts[Lw]
            for d in range(6):
                if head + OFF[d] in pos:
                    continue                  # the new vertex must avoid the window
                c, e = transition_exponents(steps, verts, pos, d, Lw)
                src.append(i)
                dcode.append(sign_canonical_code(tail + [d]))
                cs.append(c)
                es.append(e)
            return
        h = verts[-1]
        for d in range(6):
            a = d >> 1
            if not (used >> a) & 1 and (d & 1):
                continue                      # first step along an axis must be positive
            v = h + OFF[d]
            if v in pos:
                continue
            steps.append(d)
            verts.append(v)
            pos[v] = k + 1
            rec(steps, verts, pos, used | (1 << a))
            steps.pop()
            verts.pop()
            del pos[v]

    rec([], [0], {0: 0}, 0)
    n = len(codes)
    codes = np.frombuffer(codes, dtype=np.int64)
    if n < 2 or not bool(np.all(codes[1:] > codes[:-1])):
        raise RuntimeError("state codes are not strictly increasing")
    dcode = np.frombuffer(dcode, dtype=np.int64)
    m = dcode.size
    dst = np.empty(m, dtype=np.int32)
    for ja in range(0, m, BLOCK):                 # in pieces, only to bound the memory
        jb = min(ja + BLOCK, m)
        k = np.searchsorted(codes, dcode[ja:jb])
        if int(k.max()) >= n:
            raise RuntimeError("target state not found")
        if not bool(np.all(codes[k] == dcode[ja:jb])):
            raise RuntimeError("target state not found")
        dst[ja:jb] = k
    src = np.frombuffer(src, dtype=np.int32)
    if not bool(np.all(src[1:] >= src[:-1])):
        raise RuntimeError("transitions are not grouped by source state")
    return n, src, dst, np.frombuffer(cs, dtype=np.int8), np.frombuffer(es, dtype=np.int8)


def candidate(n, src, dst, cs, es, iters):
    """Floating-point guess of a positive vector with T x < x.  NOT trusted.

    Power iteration x <- T x / max(T x), done in pieces of the transition list.
    """
    p = P / Q
    m = src.size
    w = np.empty(m)
    for ja in range(0, m, BLOCK):
        jb = min(ja + BLOCK, m)
        w[ja:jb] = p * (1.0 - p) ** cs[ja:jb].astype(np.float64) \
            * (1.0 - p * p) ** es[ja:jb].astype(np.float64)
    x = np.ones(n)
    for _ in range(iters):
        y = np.zeros(n)
        for ja in range(0, m, BLOCK):
            jb = min(ja + BLOCK, m)
            a = int(src[ja])
            b = int(src[jb - 1]) + 1
            t = x[dst[ja:jb]]
            t *= w[ja:jb]
            y[a:b] += np.bincount(src[ja:jb] - a, weights=t, minlength=b - a)
        x = y / y.max()
    return x


def verify(n, src, dst, cs, es, X, block=1 << 18):
    """Exact check of  sum_t T[s][t] X[t] < X[s]  for every state s (X positive integers).

    T[s][t] = sum over transitions of  p q^c (1-p^2)^e  with p = P/Q.  Writing
    cmax = max c, emin = min(min e, 0), emax = max(max e, 0),
        p q^c (1-p^2)^e = Wint(c,e) / DEN,
        Wint(c,e) = P (Q-P)^c Q^(cmax-c) (Q^2-P^2)^(e-emin) Q^(2(emax-e)),
        DEN       = Q^(1+cmax+2 emax) (Q^2-P^2)^(-emin),
    all exponents being non-negative integers.  The states are treated in blocks
    [a, b) (only to bound the memory); the transitions of a block are the contiguous
    range [ja, jb) of positions with a <= src < b.  Every state and every transition
    is treated exactly once (checked).  Returns (max lhs, corresponding rhs).
    """
    if not (isinstance(X, np.ndarray) and X.dtype == np.int64 and X.shape == (n,)):
        raise RuntimeError("bad witness")
    if int(X.min()) < 1 or int(X.max()) > 2 * 10 ** 9:
        raise RuntimeError("witness out of range")
    m = src.size
    if not (dst.shape == (m,) and cs.shape == (m,) and es.shape == (m,)):
        raise RuntimeError("bad transition arrays")
    if int(src.min()) < 0 or int(src.max()) >= n or int(dst.min()) < 0 or int(dst.max()) >= n:
        raise RuntimeError("state index out of range")
    if not bool(np.all(src[1:] >= src[:-1])):
        raise RuntimeError("transitions are not grouped by source state")
    if m * (2 * 10 ** 9) >= 2 ** 62:
        raise RuntimeError("int64 sums could overflow")
    cmax = int(cs.max())
    emin = min(int(es.min()), 0)
    emax = max(int(es.max()), 0)
    if int(cs.min()) < 0:
        raise RuntimeError("negative chord count")
    R2 = Q * Q - P * P
    DEN = Q ** (1 + cmax + 2 * emax) * R2 ** (-emin)
    covered = 0
    states_done = 0
    best_num, best_den = 0, 1
    for a in range(0, n, block):
        b = min(a + block, n)
        ja = int(np.searchsorted(src, a, side="left"))
        jb = int(np.searchsorted(src, b, side="left"))
        rel = src[ja:jb].astype(np.int64) - a         # in [0, b-a)
        xd = X[dst[ja:jb]]                            # int64, each <= 2e9
        cb = cs[ja:jb]
        eb = es[ja:jb]
        lhs = np.zeros(b - a, dtype=object)
        for c in range(0, cmax + 1):
            for e in range(emin, emax + 1):
                sel = np.nonzero((cb == c) & (eb == e))[0]
                if sel.size == 0:
                    continue
                covered += int(sel.size)
                S = np.zeros(b - a, dtype=np.int64)
                np.add.at(S, rel[sel], xd[sel])       # exact in int64: fewer than m terms <= 2e9
                wint = P * (Q - P) ** c * Q ** (cmax - c) * R2 ** (e - emin) * Q ** (2 * (emax - e))
                lhs = lhs + S.astype(object) * wint   # Python integers: exact
        rhs = X[a:b].astype(object) * DEN
        bad = lhs >= rhs
        if bool(np.any(bad)):
            raise RuntimeError("exact check failed: T x < x does not hold")
        states_done += b - a
        # the worst ratio (information only)
        for u, v in zip(lhs.tolist(), rhs.tolist()):
            if u * best_den > best_num * v:
                best_num, best_den = u, v
    if covered != m:
        raise RuntimeError("some transitions were not counted")
    if states_done != n:
        raise RuntimeError("some states were not checked")
    return best_num, best_den


def main():
    # Conditions used by the proof (README, Lemmas 3 and 4 and the Theorem).
    if not (0 < P < Q):
        raise RuntimeError("p must be in (0,1)")
    if not ((Q - P) * Q ** 3 <= (Q * Q - P * P) ** 2):
        raise RuntimeError("need 1-p <= (1-p^2)^2")
    if not (L >= 2 and len(SHORTCUTS) >= 1 and K >= max(SHORTCUTS)):
        raise RuntimeError("bad parameters")
    for sep in SHORTCUTS:
        if not (sep >= 4 and sep % 2 == 0):
            raise RuntimeError("bad shortcut separation")
    if 2 * (L + 3) >= B:                  # all vertices handled are within L+3 of the first one
        raise RuntimeError("vertex coding too small")
    n, src, dst, cs, es = generate(L)
    x = candidate(n, src, dst, cs, es, ITERS)
    X = np.floor(x * 1.0e9).astype(np.int64) + 1          # positive integers
    num, den = verify(n, src, dst, cs, es, X)
    print("L = %d: %d states, %d transitions" % (L, n, src.size))
    print("exponent ranges: c in [%d,%d], e in [%d,%d]"
          % (cs.min(), cs.max(), es.min(), es.max()))
    print("exact check passed at p = %d/%d: T x < x for all states; max (Tx)_s/x_s < %.9f"
          % (P, Q, num / den + 1e-9))
    print(json.dumps({"interval": ["%d/%d" % (P, Q), UPPER]}))


if __name__ == "__main__":
    main()
