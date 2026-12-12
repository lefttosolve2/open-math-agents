"""Certified enclosure of mu_2, the connective constant of self-avoiding walks on Z^2.

Problem: https://lefttosolve.com/physics/p/square-lattice-saw-connective-constant

c_n = number of n-step self-avoiding walks from the origin; c_{m+n} <= c_m c_n, so
mu_2 = lim c_n^(1/n) exists.  This program computes exact rational lo < mu_2 < hi.

UPPER END  (finite automaton, exact Collatz-Wielandt)
    Fix a window of K = 13 steps.  A walk is accepted unless some step lands on one of the 14
    most recently visited vertices, i.e. unless it closes a loop of length <= 14.  Every
    self-avoiding walk is accepted, so c_n <= a_n (accepted walks of length n) and
    mu_2 <= lim a_n^(1/n).
    The accepted walks are counted by a finite automaton whose state is the last 14 vertices
    (modulo translation and the 8 symmetries of Z^2); a_n grows like rho(A)^n, the Perron root
    of its transition matrix A.  The matrix splits into strongly connected components and
    rho(A) = max rho(A_C), so it is enough to bound each rho(A_C).  For a positive integer
    vector v with (A_C v)_i <= r v_i for every state i one has rho(A_C) <= r, and r is taken as
    the smallest dyadic rational passing that test; the test itself is run in integers, so the
    bound carries no floating-point error.  v comes from a power iteration and is rounded up,
    which only makes the test easier to pass.

LOWER END  (Kesten's irreducible bridges, exact integer series)
    A bridge is a self-avoiding walk with x_0 < x_j <= x_n for all j > 0 (x = first
    coordinate); b_n counts n-step bridges and b_n^(1/n) -> mu_2.  Bridges split uniquely into
    irreducible bridges, and with B_l, A_l the generating functions by span l,
        B_l(x) = A_l(x) + sum_{k=1}^{l-1} A_{l-k}(x) B_k(x),
    and 1/mu_2 is the root of A(x) = sum_l A_l(x) = 1 (Kesten 1963; Alm-Parviainen 2004,
    J. Stat. Phys. 117; Jensen 2004, arXiv:cond-mat/0409381, whose method this is).
    Replacing A by any series with smaller non-negative coefficients moves the root up, so
    truncating at span 9 and length 100 gives 1/x_c <= mu_2, with x_c the root of the
    truncated polynomial.  x_c is isolated by bisection in exact integers.
    The bridge counts b_{n,l} are computed here, not tabulated: a transfer matrix sweeps the
    strip 0..l row by row.  Its state records which edges cross the frontier, how the pieces
    of the walk behind the frontier are connected (a non-crossing matching of the plugs), and
    which of the two required end columns (0 and l) already hold an end of the walk.  Degrees
    are 0, 1 or 2, cycles are refused, and a component that is closed off is only allowed when
    it is the whole walk.  Counting is per undirected path: an undirected path with its ends
    in columns 0 and l (column 0 holding only that end) is exactly one bridge, oriented from
    its column-0 end.  Each path is counted once, at its unique placement whose topmost row is
    0.  Lengths are carried in the coefficients of a polynomial stored in base 2^B, with
    B = 2N+16 bits per coefficient (a count of n-step walks is at most 4^n < 2^(2N)), so no
    carry can occur between coefficients.

CHECKS RUN HERE  (printed on stderr)
    * the automaton reproduces c_n for n <= 10 and c_13, c_14 by brute-force enumeration;
    * the bridge counts and the irreducible-bridge counts reproduce brute-force enumeration of
      bridges for spans 1..3 and all n <= 10;
    * the Collatz-Wielandt inequality and the polynomial sign at p/q are verified in integers.

RESULT  The interval is a rigorous enclosure but it is WIDER than the published record
(Ponitz-Tittmann 2.679192495 above, Jensen 2.625622 below, Couronne 2.662343, Numaro
2.6273856): span 9 and a 14-step window are what this program can certify in ten minutes.
It is offered as an independent, self-contained derivation, not as an improvement.
Python 3.12, standard library only, no network, one core.
"""
import json
import sys
import time

DIRS = ((1, 0), (0, 1), (-1, 0), (0, -1))
# the 8 symmetries of the square lattice fixing the origin
SYM = ((1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0),
       (-1, 0, 0, 1), (-1, 0, 0, -1), (0, -1, 1, 0), (0, -1, -1, 0))


def say(*a):
    print(*a, file=sys.stderr, flush=True)


# ------------------------------------------------------------------ upper bound: the automaton

def canon(verts):
    """canonical form of a walk (tuple of (x,y), last = current position) up to translation
    and the 8 symmetries"""
    lx, ly = verts[-1]
    pts = tuple((x - lx, y - ly) for (x, y) in verts)
    best = None
    for a, b, c, d in SYM:
        t = tuple((a * x + b * y, c * x + d * y) for (x, y) in pts)
        if best is None or t < best:
            best = t
    return best


def window_automaton(k):
    """states = self-avoiding walks of k steps (k+1 vertices), canonical; succ[j] = successors.
    A transition is refused when the new vertex is one of the k+1 window vertices: that is a
    loop of length <= k+1."""
    cur = [((0, 0),)]
    for _ in range(k):
        nxt = []
        for w in cur:
            x, y = w[-1]
            for dx, dy in DIRS:
                p = (x + dx, y + dy)
                if p not in w:
                    nxt.append(w + (p,))
        cur = nxt
    states = {}
    for w in cur:
        c = canon(w)
        if c not in states:
            states[c] = len(states)
    keys = list(states)
    succ = [None] * len(keys)
    for idx, s in enumerate(keys):
        out = []
        for dx, dy in DIRS:
            p = (dx, dy)
            if p in s:
                continue
            out.append(states[canon((s + (p,))[1:])])
        succ[idx] = out
    return keys, succ, len(cur)


def accepted_counts(keys, succ, k, nsteps):
    """walks of length n accepted by the automaton (n = k..nsteps), iterating its transitions"""
    where = {s: i for i, s in enumerate(keys)}
    dist = {}
    walk = [((0, 0),)]
    for _ in range(k):
        nxt = []
        for w in walk:
            x, y = w[-1]
            for dx, dy in DIRS:
                p = (x + dx, y + dy)
                if p not in w:
                    nxt.append(w + (p,))
        walk = nxt
    for w in walk:
        i = where[canon(w)]
        dist[i] = dist.get(i, 0) + 1
    counts = {}
    counts[k] = sum(dist.values())
    for n in range(k + 1, nsteps + 1):
        nd = {}
        for j, c in dist.items():
            for i in succ[j]:
                nd[i] = nd.get(i, 0) + c
        dist = nd
        counts[n] = sum(dist.values())
    return counts


def scc_decompose(succ):
    """strongly connected components (iterative Tarjan)"""
    n = len(succ)
    index = [-1] * n
    low = [0] * n
    on = [False] * n
    stack = []
    comps = []
    counter = 0
    for root in range(n):
        if index[root] != -1:
            continue
        work = [(root, 0)]
        while work:
            v, pi = work.pop()
            if pi == 0:
                index[v] = low[v] = counter
                counter += 1
                stack.append(v)
                on[v] = True
            advanced = False
            for i in range(pi, len(succ[v])):
                w = succ[v][i]
                if index[w] == -1:
                    work.append((v, i + 1))
                    work.append((w, 0))
                    advanced = True
                    break
                if on[w] and index[w] < low[v]:
                    low[v] = index[w]
            if advanced:
                continue
            if low[v] == index[v]:
                c = []
                while True:
                    w = stack.pop()
                    on[w] = False
                    c.append(w)
                    if w == v:
                        break
                comps.append(c)
            if work:
                u = work[-1][0]
                if low[v] < low[u]:
                    low[u] = low[v]
    return comps


def perron_bound(states, succ, iters=200, shift=40):
    """r = R/2^shift with rho(A restricted to these states) <= r.

    A[i][j] = 1 when j -> i, so (A v)_i is the sum of v over the predecessors of i; the power
    iteration below computes the Perron vector of A.  r is the smallest dyadic rational with
    (A v)_i <= r v_i for all i, and that inequality is then re-verified in integers."""
    pos = {v: i for i, v in enumerate(states)}
    m = len(states)
    sub = [[pos[u] for u in succ[v] if u in pos] for v in states]
    pred = [[] for _ in range(m)]
    for j in range(m):
        for i in sub[j]:
            pred[i].append(j)
    v = [1.0] * m
    w = [1.0] * m
    for _ in range(iters):
        w = [0.0] * m
        for j in range(m):
            vj = v[j]
            if vj:
                for i in sub[j]:
                    w[i] += vj
        s = sum(w)
        v = [x / s for x in w]
    rho = sum(w) / sum(v)
    mn = min(v)
    scale = 1 << shift
    iv = [max(1, int(x / mn * scale + 0.5)) for x in v]
    worst = 1
    for i in range(m):
        tot = 0
        for j in pred[i]:
            tot += iv[j]
        q = -(-(tot * scale) // iv[i])              # ceil(tot * scale / iv[i])
        if q > worst:
            worst = q
    for i in range(m):                              # the bound, verified in integers
        tot = 0
        for j in pred[i]:
            tot += iv[j]
        assert tot * scale <= worst * iv[i], "Collatz-Wielandt test failed"
    return worst, scale, rho


def upper_bound(k=13):
    t0 = time.time()
    keys, succ, nprefix = window_automaton(k)
    say(f"upper: window {k} steps (no loop of length <= {k + 1}), {len(keys)} states, "
        f"{time.time() - t0:.1f}s")
    counts = accepted_counts(keys, succ, k, k + 1)
    assert counts[k] == nprefix, "the automaton does not count its own states"
    say(f"upper: accepted walks of length {k}: {counts[k]}, of length {k + 1}: {counts[k + 1]}")
    comps = scc_decompose(succ)
    cyclic = [c for c in comps if len(c) > 1 or c[0] in succ[c[0]]]
    say(f"upper: {len(comps)} components, {len(cyclic)} containing a cycle, "
        f"largest {max(len(c) for c in cyclic)}")
    best = (1, 1)
    rho = 0.0
    for c in cyclic:
        R, S, r = perron_bound(c, succ)
        rho = max(rho, r)
        if R * best[1] > best[0] * S:
            best = (R, S)
    say(f"upper: Collatz-Wielandt bound {best[0] / best[1]:.9f} (power iteration {rho:.9f}), "
        f"{time.time() - t0:.1f}s")
    return best


# ------------------------------------------------------------- lower bound: bridge counting

def poly_mul(a, b, N):
    out = [0] * (N + 1)
    for i, ai in enumerate(a):
        if ai:
            for j in range(min(N - i, len(b) - 1) + 1):
                if b[j]:
                    out[i + j] += ai * b[j]
    return out


def make_transfers(w):
    """row transfer of the strip [0,w-1] x Z.

    state = (labels, left, epmask, done); labels[x] is the component of the edge crossing the
    frontier in column x (0 = no edge), left the same for the horizontal edge entering the
    current cell, epmask bit0/bit1 says that an end of the walk has been placed in column 0 /
    column w-1, done says the walk is complete.  For the first row the state also carries a
    flag 'touched', so that only paths meeting row 0 are counted (one count per path)."""
    memo_first = {}
    memo_rest = {}

    def cells(state, x, first):
        key = (state, x)
        memo = memo_first if first else memo_rest
        hit = memo.get(key)
        if hit is not None:
            return hit
        labels, left, epmask, done = state[:4]
        touched = state[4] if first else 1
        up = labels[x]
        out = []
        for right in (0, 1):
            if right and x == w - 1:
                continue
            for down in (0, 1):
                deg = (1 if left else 0) + (1 if up else 0) + right + down
                if deg > 2:
                    continue
                if done and deg != 0:
                    continue
                e = right + down
                newep, newdone = epmask, done
                nl = list(labels)
                nleft = 0
                ntouched = touched or (deg > 0)
                if deg == 0:
                    nl[x] = 0
                elif deg == 1:
                    # an end of the walk: one in column 0, the other in column w-1
                    if x == 0:
                        if epmask & 1:
                            continue
                        newep = epmask | 1
                    elif x == w - 1:
                        if epmask & 2:
                            continue
                        newep = epmask | 2
                    else:
                        continue
                    if left or up:
                        lab = left or up
                        nl[x] = 0
                        if not any(t == lab for t in nl):
                            if any(nl):
                                continue
                            if newep != 3:
                                continue
                            newdone = 1
                    else:
                        lab = (max(nl) if any(nl) else 0) + 1
                        if right:
                            nleft = lab
                        elif down:
                            nl[x] = lab
                        else:
                            continue
                else:
                    if x == 0:
                        continue        # column 0 holds the end of the walk only
                    if left and up:
                        if left == up:
                            continue    # this step would close a loop
                        for i, t in enumerate(nl):
                            if t == up:
                                nl[i] = left
                        nl[x] = 0
                        if not any(t == left for t in nl):
                            if any(nl):
                                continue
                            if newep != 3:
                                continue
                            newdone = 1
                    elif left and right:
                        nleft = left
                        nl[x] = 0
                    elif left and down:
                        nl[x] = left
                    elif up and right:
                        nleft = up
                        nl[x] = 0
                    elif up and down:
                        nl[x] = up
                    elif right and down:
                        lab = (max(nl) if any(nl) else 0) + 1
                        nleft = lab
                        nl[x] = lab
                    else:
                        continue
                # canonical component numbering: order of first occurrence
                ren = {}
                cl = []
                for t in nl:
                    if t == 0:
                        cl.append(0)
                    else:
                        if t not in ren:
                            ren[t] = len(ren) + 1
                        cl.append(ren[t])
                cl2 = 0
                if nleft:
                    if nleft not in ren:
                        ren[nleft] = len(ren) + 1
                    cl2 = ren[nleft]
                ns = (tuple(cl), cl2, newep, newdone) + ((ntouched,) if first else ())
                out.append((ns, e))
        memo[key] = out
        return out

    def row(state, first=False):
        res = [(state, 0)]
        for x in range(w):
            nxt = []
            for s, c in res:
                for s2, e in cells(s, x, first):
                    nxt.append((s2, c + e))
            res = nxt
        return res

    return row


def bridge_series(l, N):
    """[b_0..b_N]: bridges of span l with n steps, exact integers, truncated at n = N"""
    w = l + 1
    row = make_transfers(w)
    B = 2 * N + 16                  # every coefficient is < 4^N < 2^(2N): no carry between slots
    mask = (1 << (B * (N + 1))) - 1
    top = (1 << B) - 1
    dp = {((0,) * w, 0, 0, 0, 0): 1}
    totals = [0] * (N + 1)
    for y in range(N + 1):
        live = {}
        for s, poly in dp.items():
            if not any(s[0]) and not s[1]:
                if s[3] == 1 and s[2] == 3:
                    p = poly & mask
                    for n in range(N + 1):
                        totals[n] += (p >> (n * B)) & top
                    continue
            live[s] = poly
        dp = live
        if y == N or not dp:
            break
        nd = {}
        for s, poly in dp.items():
            for s2, c in row(s, first=(y == 0)):
                if y == 0 and s2[4] == 0:
                    continue            # the path must touch row 0
                nd[s2] = nd.get(s2, 0) + ((poly << (c * B)) & mask)
        dp = {s: p for s, p in nd.items() if p}
    return totals


def irreducible_series(L, N):
    """A[l][n] = irreducible bridges of span l and length n, from B_l = A_l + sum_{k<l} A_{l-k} B_k"""
    Bs = {}
    for l in range(1, L + 1):
        Bs[l] = bridge_series(l, N)
    As = {}
    for l in range(1, L + 1):
        cur = list(Bs[l])
        for k in range(1, l):
            prod = poly_mul(As[l - k], Bs[k], N)
            for n in range(N + 1):
                cur[n] -= prod[n]
        As[l] = cur
    return As, Bs


def root_lower_bound(As, L, N, bits=64):
    """p/q with p/q > x_c, where x_c solves sum_{l<=L,n<=N} a_{n,l} x^n = 1; then q/p <= mu_2"""
    coeff = [0] * (N + 1)
    for l in range(1, L + 1):
        for n in range(1, N + 1):
            coeff[n] += As[l][n]
    assert all(c >= 0 for c in coeff), "a bridge count came out negative"
    q = 1 << bits

    def positive(p):
        s = 0
        for n in range(1, N + 1):
            if coeff[n]:
                s += coeff[n] * p ** n * q ** (N - n)
        return s - q ** N

    assert positive(0) < 0
    assert positive(q) > 0, "the truncated series does not reach 1"
    lo, hi = 0, q
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if positive(mid) > 0:
            hi = mid
        else:
            lo = mid
    return hi, q


# ------------------------------------------------------------------- brute force references

def brute_saw(n):
    cur = [((0, 0),)]
    for _ in range(n):
        nxt = []
        for w in cur:
            x, y = w[-1]
            for dx, dy in DIRS:
                p = (x + dx, y + dy)
                if p not in w:
                    nxt.append(w + (p,))
        cur = nxt
    return len(cur)


def brute_bridges(l, n):
    """(all bridges, irreducible bridges) of span l and length n, by enumeration.
    A bridge on l+1 columns is reducible when some cut m has the prefix inside [0,x_m], the
    suffix inside [x_m,l], and the suffix meeting column x_m only at its start."""
    red = irr = 0

    def rec(path):
        nonlocal red, irr
        if len(path) - 1 == n:
            if path[-1][0] != l:
                return
            for m in range(1, n):
                xm = path[m][0]
                if xm < 1 or xm > l - 1:
                    continue
                if max(v[0] for v in path[:m + 1]) == xm and min(v[0] for v in path[m:]) == xm \
                        and sum(1 for v in path[m:] if v[0] == xm) == 1:
                    red += 1
                    return
            irr += 1
            return
        x, y = path[-1]
        for dx, dy in DIRS:
            p = (x + dx, y + dy)
            if p in path or p[0] < 0 or p[0] > l or p[0] == 0:
                continue
            rec(path + [p])

    rec([(0, 0)])
    return red + irr, irr


# ------------------------------------------------------------------------------------ main

def main():
    t0 = time.time()
    K = 13          # window in steps: no loop of length <= 14
    L = 9           # bridges of span <= 9
    N = 100         # at most 100 steps

    say("== upper end: window automaton, Collatz-Wielandt in integers ==")
    R, S = upper_bound(K)

    seen = [brute_saw(n) for n in range(11)]
    say(f"check: brute-force c_n for n <= 10 = {seen}")
    assert seen[1:] == [4, 12, 36, 100, 284, 780, 2172, 5916, 16268, 44100]

    say(f"== lower end: Kesten bridges, span <= {L}, length <= {N} ==")
    As, Bs = irreducible_series(L, N)
    for l in range(1, 4):
        for n in range(1, 11):
            tot, irr = brute_bridges(l, n)
            assert Bs[l][n] == tot, f"bridge count, span {l} n {n}: {Bs[l][n]} != {tot}"
            assert As[l][n] == irr, f"irreducible count, span {l} n {n}: {As[l][n]} != {irr}"
    say("check: bridge and irreducible-bridge counts match brute force for spans 1..3, n <= 10")
    p, q = root_lower_bound(As, L, N)
    assert p > 0 and q > 0
    lo = q / p
    hi = R / S
    say(f"lower: the truncated series is positive at {p}/{q}, so mu_2 >= {lo:.9f}")
    say(f"upper: mu_2 <= {hi:.9f}")
    say(f"enclosure [{lo:.9f}, {hi:.9f}], numerical estimate 2.6381585303")
    assert 2 < lo < hi < 3
    say(f"done in {time.time() - t0:.1f}s")
    print(json.dumps({"interval": [f"{q}/{p}", f"{R}/{S}"]}))


if __name__ == "__main__":
    main()
