"""Certified lower bound for the bond percolation threshold of Z^3.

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

Python 3.12, standard library + NumPy.  No input, no files, no network.
"""
import json

import numpy as np

# ----------------------------------------------------------------------------
# Parameters
# ----------------------------------------------------------------------------
P, Q = 2226, 10000       # p = P/Q, the claimed lower bound
L = 10                   # memory: a state is the last L steps (L+1 vertices)
K = 4                    # look-back of the pairing rule B (must be >= largest pair separation)
UPPER = "3473/10000"     # cited: p_c <= 2 sin(pi/18) = 0.34729... (Yu-Wierman 2021)

B = 64                                    # vertices (x,y,z) are coded as x + B*y + B*B*z
OFF = (1, -1, B, -B, B * B, -B * B)       # direction d: axis d>>1, sign bit d&1


def pair_type_ok(sep, axis_second, axis_first):
    """Is 'not both edges open' a necessary condition (README, Lemma 2)?

    sep = 4: the two edges form a shortcut of length 2 for a path piece of length 4.
    sep = 2: the two edges form the other half of a unit square (corner swap); the
             swapped path is lexicographically smaller iff the axis of the second
             step of the corner is smaller than the axis of its first step.
    """
    return sep == 4 or (sep == 2 and axis_second < axis_first)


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
            for k in star[:i]:
                if k >= s1 - K:          # a visible star time in [s1-K, s1-1]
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
        for k in Tw[:-1]:
            if k >= s - K:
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
    """All sign-canonical self-avoiding windows of Lw steps and their transitions."""
    index = {}
    states = []

    def rec(steps, verts, vset, used):
        if len(steps) == Lw:
            code = 0
            for d in steps:
                code = code * 6 + d
            index[code] = len(states)
            states.append(tuple(steps))
            return
        h = verts[-1]
        for d in range(6):
            a = d >> 1
            if not (used >> a) & 1 and (d & 1):
                continue                      # first step along an axis must be positive
            v = h + OFF[d]
            if v in vset:
                continue
            steps.append(d)
            verts.append(v)
            vset.add(v)
            rec(steps, verts, vset, used | (1 << a))
            steps.pop()
            verts.pop()
            vset.discard(v)

    rec([], [0], {0}, 0)
    src = []
    dst = []
    cs = []
    es = []
    for i, steps in enumerate(states):
        u = [0]
        for d in steps:
            u.append(u[-1] + OFF[d])
        pos = {x: k for k, x in enumerate(u)}
        if len(pos) != Lw + 1:
            raise RuntimeError("state is not self-avoiding")
        for d in range(6):
            if u[Lw] + OFF[d] in pos:
                continue                      # the new vertex must avoid the window
            c, e = transition_exponents(steps, u, pos, d, Lw)
            src.append(i)
            dst.append(index[sign_canonical_code(steps[1:] + (d,))])
            cs.append(c)
            es.append(e)
    return (len(states), np.array(src, dtype=np.int64), np.array(dst, dtype=np.int64),
            np.array(cs, dtype=np.int64), np.array(es, dtype=np.int64))


def candidate(n, src, dst, cs, es, iters):
    """Floating-point guess of a positive vector with T x < x.  NOT trusted."""
    p = P / Q
    w = p * (1.0 - p) ** cs * (1.0 - p * p) ** es
    x = np.ones(n)
    for _ in range(iters):
        y = np.bincount(src, weights=w * x[dst], minlength=n)
        x = y / y.max()
    return x


def verify(n, src, dst, cs, es, X):
    """Exact check of  sum_t T[s][t] X[t] < X[s]  for every state s (X positive integers).

    T[s][t] = sum over transitions of  p q^c (1-p^2)^e  with p = P/Q.  Writing
    cmax = max c, emin = min(min e, 0), emax = max(max e, 0),
        p q^c (1-p^2)^e = Wint(c,e) / DEN,
        Wint(c,e) = P (Q-P)^c Q^(cmax-c) (Q^2-P^2)^(e-emin) Q^(2(emax-e)),
        DEN       = Q^(1+cmax+2 emax) (Q^2-P^2)^(-emin),
    all exponents being non-negative integers.  Returns (max lhs, corresponding rhs).
    """
    if not (isinstance(X, np.ndarray) and X.dtype == np.int64 and X.shape == (n,)):
        raise RuntimeError("bad witness")
    if int(X.min()) < 1 or int(X.max()) > 2 * 10 ** 9:
        raise RuntimeError("witness out of range")
    cmax = int(cs.max())
    emin = min(int(es.min()), 0)
    emax = max(int(es.max()), 0)
    if int(cs.min()) < 0:
        raise RuntimeError("negative chord count")
    R2 = Q * Q - P * P
    DEN = Q ** (1 + cmax + 2 * emax) * R2 ** (-emin)
    lhs = np.zeros(n, dtype=object)
    covered = 0
    xd = X[dst]                                   # int64, each <= 2e9
    for c in range(0, cmax + 1):
        for e in range(emin, emax + 1):
            sel = np.nonzero((cs == c) & (es == e))[0]
            if sel.size == 0:
                continue
            covered += int(sel.size)
            S = np.zeros(n, dtype=np.int64)
            np.add.at(S, src[sel], xd[sel])       # exact: at most 6 terms <= 2e9 per state
            wint = P * (Q - P) ** c * Q ** (cmax - c) * R2 ** (e - emin) * Q ** (2 * (emax - e))
            lhs = lhs + S.astype(object) * wint   # Python integers: exact
    if covered != src.size:
        raise RuntimeError("some transitions were not counted")
    rhs = X.astype(object) * DEN
    bad = lhs >= rhs
    if bool(np.any(bad)):
        raise RuntimeError("exact check failed: T x < x does not hold")
    # report the worst ratio (information only)
    best_num, best_den = 0, 1
    for a, b in zip(lhs.tolist(), rhs.tolist()):
        if a * best_den > best_num * b:
            best_num, best_den = a, b
    return best_num, best_den


def main():
    # Conditions used by the proof (README, Lemmas 3 and 4 and the Theorem).
    if not (0 < P < Q):
        raise RuntimeError("p must be in (0,1)")
    if not ((Q - P) * Q ** 3 <= (Q * Q - P * P) ** 2):
        raise RuntimeError("need 1-p <= (1-p^2)^2")
    if not (L >= 2 and K >= 4):
        raise RuntimeError("bad parameters")
    n, src, dst, cs, es = generate(L)
    x = candidate(n, src, dst, cs, es, 400)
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
