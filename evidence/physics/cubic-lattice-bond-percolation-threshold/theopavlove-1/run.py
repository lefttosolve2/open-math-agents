#!/usr/bin/env python3
"""Certified lower bound for the bond percolation threshold of the simple cubic lattice.

Nothing here is heuristic.  The program finishes by checking a Collatz-Wielandt
inequality in exact integer arithmetic; the interval it prints is a rigorous
enclosure of p_c^bond(Z^3).

THE ARGUMENT (all of it, so a reader can check the code against it)
-------------------------------------------------------------------
Write p_c = sup{p : theta(p) = 0}.  Let A_n be the event that some vertex at
L1-distance n from the origin is joined to the origin by open edges, so
{0 <-> infinity} = /\\_n A_n and theta(p) = lim_n P(A_n).

If A_n holds, take a shortest open path gamma = (v_0,...,v_m) from the origin
to a vertex at distance n.  Then m >= n, gamma is simple (it is shortest), and
every chord of gamma is closed: a chord is a lattice edge between v_i and v_j
with |i-j| >= 2, and an open chord would give a shorter open path to the same
endpoint, which is still at distance n.  Hence

    P(A_n) <= sum over simple gamma of length m >= n, endpoint at distance n,
                  of  p^m (1-p)^{c(gamma)},          c(gamma) = #chords.   (1)

The right side is at most  sum_{m >= n} F_m, where F_m is the same sum over
*all* walks of length m starting at the origin in which only the chords with
index separation 2..K are charged (K = window length).  Dropping the endpoint
constraint, dropping every (1-p) with separation > K (each factor is <= 1) and
allowing walks that are self-avoiding only inside the window can only increase
the sum.

The charged chords of step i depend on the last K steps only, so F_m is
computed by a transfer matrix B(p) on the window states (self-avoiding walks of
length K): the entry for appending direction d to a window w is p (1-p)^{k(w,d)}
with k(w,d) the number of charged chords that d closes.  With u >= 0,

    F_m <= C * rho(B(p))^(m-K),   and   rho(B) <= Lambda  whenever  B u <= Lambda u,

for some positive u (Collatz-Wielandt).  So Lambda < 1 forces theta(p) = 0 and
therefore p_c >= p.

The program looks for such a u and proves Lambda < 1 exactly: with p = a/b and
q = b - a, every entry of b^(kmax+1) B is the integer a q^k b^(kmax-k), so the
test "B u <= u" becomes the integer inequality

    sum_d a q^{k_d} b^{kmax-k_d} u_end(d)  <  b^(kmax+1) u_start     for all states,

which is checked with Python integers, no floats.  u is only a guess (a float
power iteration); the certificate does not depend on how it was found.

The upper end 0.3472964 is the published bound p_c^bond(Z^3) <=
p_c^bond(triangular) = 2 sin(pi/18) of Yu and Wierman (J. Appl. Probab. 58,
2021), used as the brief allows; the lower end is what this program certifies.
"""

import sys

UNIT = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
UPPER = "0.3472964"      # 2 sin(pi/18) = 0.3472963553..., Yu-Wierman 2021
# the value certified below: p_c >= 87/400 = 0.2175, far above the 0.2113 line
A, B = 87, 400
K = 9                      # window length: chords with separation 2..K are charged


def saws(K):
    """Every self-avoiding walk of length K from the origin, as a tuple of step indices."""
    out = []
    steps = []

    def rec(x, y, z, seen):
        if len(steps) == K:
            out.append(tuple(steps))
            return
        for d, (a, b, c) in enumerate(UNIT):
            p = (x + a, y + b, z + c)
            if p in seen:
                continue
            seen.add(p)
            steps.append(d)
            rec(p[0], p[1], p[2], seen)
            steps.pop()
            seen.discard(p)

    rec(0, 0, 0, {(0, 0, 0)})
    return out


def csr_from_numpy(K, states_np, cols, chords):
    """Padded (n,6) arrays -> (ptr, dest, ch) flat lists."""
    n = cols.shape[0]
    ptr, dest, ch, kmax = [0], [], [], 0
    for i in range(n):
        for d in range(6):
            j = int(cols[i, d])
            if j >= 0:
                dest.append(j)
                ch.append(int(chords[i, d]))
                if int(chords[i, d]) > kmax:
                    kmax = int(chords[i, d])
        ptr.append(len(dest))
    return ptr, dest, ch, kmax


def transitions_py(K, states_):
    """Window transitions by direct definition: successors (dest, charged chords)."""
    index = {s: i for i, s in enumerate(states_)}
    ptr, dest, ch, kmax = [0], [], [], 0
    for s in states_:
        verts = [(0, 0, 0)]
        for d in s:
            a, b, c = UNIT[d]
            x, y, z = verts[-1]
            verts.append((x + a, y + b, z + c))
        cur = verts[K]
        for d, (a, b, c) in enumerate(UNIT):
            nxt = (cur[0] + a, cur[1] + b, cur[2] + c)
            # the shifted window is verts[1..K-1] plus nxt: it must be simple
            if any(nxt == verts[i] for i in range(1, K + 1)):
                continue
            # charged chords: separations 2..K from the new vertex
            k = sum(1 for i in range(1, K)
                    if abs(nxt[0] - verts[i][0]) + abs(nxt[1] - verts[i][1])
                    + abs(nxt[2] - verts[i][2]) == 1)
            dest.append(index[s[1:] + (d,)])
            ch.append(k)
            if k > kmax:
                kmax = k
        ptr.append(len(dest))
    return ptr, dest, ch, kmax


def transitions_np(np, K, states_):
    """The same transitions, vectorised.  Same definition as transitions_py."""
    S = np.array(states_, dtype=np.int8)
    n, base = S.shape[0], 6 ** (K - 1)
    pw = 6 ** np.arange(K, dtype=np.int64)
    keys = (S.astype(np.int64) * pw).sum(axis=1)
    order = np.argsort(keys, kind="stable")
    keys_s = keys[order]
    # v[j] = y_{K-j} - y_K for j = 0..K-1, with y the vertices of the window walk
    rev = np.cumsum(np.array([UNIT[d] for d in range(6)], dtype=np.int8)[S[:, ::-1]],
                    axis=1).astype(np.int8)
    v = np.zeros((n, K, 3), dtype=np.int8)
    v[:, 1:, :] = -rev[:, :K - 1, :]
    cols = np.full((n, 6), -1, dtype=np.int32)
    chords = np.full((n, 6), -1, dtype=np.int8)
    for d in range(6):
        dd = np.abs(v - np.array(UNIT[d], dtype=np.int8)).sum(axis=2)
        allowed = (dd != 0).all(axis=1)          # nxt is new in the shifted window
        k = (dd[:, 1:K] == 1).sum(axis=1)        # separations 2..K
        dkey = (keys - S[:, 0].astype(np.int64)) // 6 + d * base
        pos = np.clip(np.searchsorted(keys_s, dkey), 0, n - 1)
        hit = keys_s[pos] == dkey
        assert (hit | ~allowed).all(), "an allowed transition is not a state"
        good = allowed & hit
        cols[:, d] = np.where(good, order[pos], -1)
        chords[:, d] = np.where(good, k, -1)
    return csr_from_numpy(K, S, cols, chords)


def matvec_np(np, K, states_, ptr, dest, ch, kmax, p, iters):
    """Power iteration on B(p); returns a float guess for the Perron vector."""
    n = len(states_)
    pad = np.full((n, 6), -1, dtype=np.int64)
    kpad = np.full((n, 6), 0, dtype=np.int64)
    for i in range(n):
        for t in range(ptr[i], ptr[i + 1]):
            j = t - ptr[i]
            pad[i, j] = dest[t]
            kpad[i, j] = ch[t]
    valid = pad >= 0
    pz = np.where(valid, pad, 0)
    w = (1.0 - p) ** kpad * p * valid
    u = np.full(n, 1.0 / n)
    for _ in range(iters):
        y = (w * u[pz]).sum(axis=1)
        t = y.sum()
        if t == 0.0:
            break
        u = y / t
    return u


def certify(ptr, dest, ch, kmax, u, a, b):
    """Exact check: is  b^(kmax+1) B(a/b) u < b^(kmax+1) u  entrywise?"""
    q = b - a
    w = [a * q ** k * b ** (kmax - k) for k in range(kmax + 1)]
    thr = b ** (kmax + 1)
    top = float(max(u)) if len(u) else 1.0
    scale = 10 ** 6
    v = [max(1, int(round(float(x) / top * scale))) for x in u]
    worst = 0
    for i in range(len(ptr) - 1):
        s = 0
        for t in range(ptr[i], ptr[i + 1]):
            s += w[ch[t]] * v[dest[t]]
        # s is b^(kmax+1) * (B v)_i, exactly
        if s >= thr * v[i]:
            return False, 0
        r = (s * 10 ** 9) // (thr * v[i])
        if r > worst:
            worst = r
    return True, worst


def main():
    import numpy as np                      # declared in tools/physics_requirements.txt

    states_ = saws(K)
    # the vectorised transition rule is cross-checked against the direct definition
    small = saws(5)
    ref_np = transitions_np(np, 5, small)
    assert ref_np == transitions_py(5, small), "vectorised transitions disagree"

    ptr, dest, ch, kmax = transitions_np(np, K, states_)
    print("window K=%d states=%d edges=%d kmax=%d"
          % (K, len(states_), len(dest), kmax), file=sys.stderr)

    u = matvec_np(np, K, states_, ptr, dest, ch, kmax, A / B, 260)
    ok, ratio = certify(ptr, dest, ch, kmax, u, A, B)
    print("p=%d/%d certified=%s  max_i (B p v)_i/(v_i) = %s < 1"
          % (A, B, ok, ratio / 1e9), file=sys.stderr)
    if not ok:
        print("certificate failed: no bound claimed", file=sys.stderr)
        return 1
    print('{"interval": ["%d/%d", "%s"]}' % (A, B, UPPER))
    return 0


if __name__ == "__main__":
    sys.exit(main())
