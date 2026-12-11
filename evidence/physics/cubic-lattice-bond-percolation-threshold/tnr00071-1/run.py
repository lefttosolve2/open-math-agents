#!/usr/bin/env python3
"""Certified rational enclosure for p_c^bond(Z^3) with an improved upper bound.

Certifies:
    0.211 <= p_c^bond(Z^3) <= 0.34719793
(a drop of 9.84e-5 below the triangular threshold 2*sin(pi/18) ~= 0.347296355).

All arithmetic is exact Python int / fractions.Fraction (zero floating-point
operations anywhere in the program).

Method overview (full proof in README.md):
  1. Covering map pi: Z^3 -> T, pi(x,y,z) = (x - z, y - z), onto the triangular
     lattice T with edge directions (1,0), (0,1), (1,1).
  2. Index-7 Eisenstein packing L_7 = {(x,y) in Z^2 : x - 3y == 0 (mod 7)} of
     pairwise edge-disjoint 15-edge full-edge triangle stars S(Delta_a)
     (3 internal edges of Delta_a plus all 12 unsubdivided external edges
     incident to Delta_a). Every up-triangle of T has either 3 internal edges
     (r = 0) or 2 external star edges and 1 uncovered edge (r = 1..6).
  3. Stage 1 (3D -> inhomogeneous 2D T(v, q_ext, p)): constructive online
     adaptive multi-entry coupling over all 59 symmetry classes of remaining
     port counts (c0, c1, c2) <= (4, 4, 4), proved via exact rational infinite-
     sheet generating functions on the lifted 1D path pi^{-1}(Delta_a),
     monotone integer floor/ceiling reduction, and exact Dinic max-flow on the
     G-orbit partition poset.
  4. Stage 2 (inhomogeneous 2D T(v, q_ext, p) -> uniform 2D T(v)): exact 5-node
     partition-poset transport showing every (q_ext, q_ext, p) up-triangle
     stochastically dominates (v, v, v), together with exact polynomial sign check
     v^3 - 3v + 1 < 0 proving v > 2*sin(pi/18) = p_c^bond(T) (Wierman 1981).
  5. Lower endpoint 0.211 from the refereed bound mu_3 <= 4.7387 (Ponitz &
     Tittmann 2000), verified as 1 / (47387/10000) > 211/1000.
"""

from collections import deque
from fractions import Fraction
from itertools import product
import json
from math import comb, prod
import sys


# Exact rational parameters (zero floats)
P_LO = Fraction(211, 1000)
MU3_UPPER = Fraction(47387, 10000)       # Ponitz & Tittmann (2000), EJC 7, R21
P_HI = Fraction(34719793, 100000000)     # 0.34719793 (physical Z^3 probability)
V_SUPER = Fraction(1736481777, 5000000000)  # 0.3472963554 > 2*sin(pi/18)
Q_EXT = Fraction(1737435947, 5000000000)    # 0.3474871894 (boosted star external prob)

# Integer scaling factor for exact monotone floor/ceiling poset reduction
MONOTONE_SCALE = 10**24

CONNECTIONS = (
    ((0,), (1,), (2,)),
    ((0,), (1, 2)),
    ((0, 1), (2,)),
    ((0, 2), (1,)),
    ((0, 1, 2),),
)


def log(msg):
    sys.stderr.write(msg + "\n")
    sys.stderr.flush()


def verify_lower_endpoint():
    """Verify 211/1000 < 1/mu_3 <= p_c^bond(Z^3) using mu_3 <= 4.7387."""
    if not (P_LO < Fraction(1, 1) / MU3_UPPER):
        raise ArithmeticError("Lower endpoint exceeds 1/mu_3")


def verify_triangular_supercritical(v):
    """Verify 0 < v < 1/2 and v^3 - 3v + 1 < 0, hence v > 2*sin(pi/18)."""
    if not (0 < v < Fraction(1, 2)):
        raise ArithmeticError("v out of (0, 1/2)")
    # f(x) = x^3 - 3x + 1 is strictly decreasing on [0, 1/2] with unique root 2*sin(pi/18)
    if not (v**3 - 3 * v + 1 < 0):
        raise ArithmeticError("v is not strictly above 2*sin(pi/18)")


def verify_l7_packing():
    """Verify the L_7 edge-disjoint packing of full-edge stars S(Delta_a) in T."""
    dirs = ((1, 0), (0, 1), (1, 1))
    delta = {(0, 0), (1, 0), (1, 1)}

    def res7(x, y):
        return (x - 3 * y) % 7

    # 1. Core vertices occupy 3 distinct residues mod L_7
    core_res = {res7(x, y) for x, y in delta}
    if len(core_res) != 3:
        raise ArithmeticError("Core vertices of Delta_0 collide mod L_7")

    # 2. Build all edges incident to Delta_0
    int_edges = set()
    ext_edges = set()
    outer_verts = set()
    for x, y in delta:
        for dx, dy in dirs:
            for sgn in (1, -1):
                u = (x, y)
                v = (x + sgn * dx, y + sgn * dy)
                e = (u, v) if u < v else (v, u)
                if e[0] in delta and e[1] in delta:
                    int_edges.add(e)
                else:
                    ext_edges.add(e)
                    outer_verts.add(e[1] if e[0] in delta else e[0])

    if len(int_edges) != 3 or len(ext_edges) != 12:
        raise ArithmeticError("Unexpected edge counts in S(Delta_0)")

    # 3. Every outer vertex lies outside all translates of Delta_a
    if any(res7(x, y) in core_res for x, y in outer_verts):
        raise ArithmeticError("Outer vertex of S(Delta_0) collides with another core")

    # 4. All 15 edges have distinct (direction, base-residue) keys mod L_7 => pairwise edge-disjoint
    edge_class = {}
    for kind, eset in (("int", int_edges), ("ext", ext_edges)):
        for u, v in eset:
            di = dirs.index((v[0] - u[0], v[1] - u[1]))
            key = (di, res7(u[0], u[1]))
            if key in edge_class:
                raise ArithmeticError(f"Edge overlap mod L_7 at {key}")
            edge_class[key] = kind
    if len(edge_class) != 15:
        raise ArithmeticError("Expected 15 distinct edge classes mod L_7")

    # 5. Classify all 7 up-triangles mod L_7:
    #    Up-triangle anchored at (x, y) has edges H=(0, x, y), V=(1, x+1, y), D=(2, x, y).
    up_int_count = 0
    up_mixed_count = 0
    for r in range(7):
        keys = ((0, r), (1, (r + 1) % 7), (2, r))
        classes = tuple(edge_class.get(k, "left") for k in keys)
        if classes == ("int", "int", "int"):
            up_int_count += 1
        elif classes.count("ext") == 2 and classes.count("left") == 1:
            up_mixed_count += 1
        else:
            raise ArithmeticError(f"Unexpected up-triangle edge classes at r={r}: {classes}")
    if up_int_count != 1 or up_mixed_count != 6:
        raise ArithmeticError("Unexpected up-triangle decomposition mod L_7")


def dinic_verify_transport(supply, arcs):
    """Run exact integer Dinic max-flow and explicitly verify flow conservation."""
    n = len(supply)
    if sum(supply) != 0:
        raise ArithmeticError("Supply does not sum to zero")
    total = sum(x for x in supply if x > 0)
    if total == 0:
        return 0

    source, sink = n, n + 1
    graph = [[] for _ in range(n + 2)]

    def add_edge(a, b, cap):
        fwd = [b, cap, len(graph[b])]
        rev = [a, 0, len(graph[a])]
        graph[a].append(fwd)
        graph[b].append(rev)
        return fwd

    arc_edges = [(i, j, add_edge(i, j, total)) for i, j in arcs]
    for i, d in enumerate(supply):
        if d > 0:
            add_edge(source, i, d)
        elif d < 0:
            add_edge(i, sink, -d)

    sent = 0
    while sent < total:
        level = [-1] * (n + 2)
        level[source] = 0
        q = deque([source])
        while q:
            a = q.popleft()
            for b, cap, _ in graph[a]:
                if cap > 0 and level[b] < 0:
                    level[b] = level[a] + 1
                    q.append(b)
        if level[sink] < 0:
            return None
        cursor = [0] * (n + 2)

        def push(u, avail):
            if u == sink:
                return avail
            while cursor[u] < len(graph[u]):
                e = graph[u][cursor[u]]
                v, cap, rev_idx = e
                if cap > 0 and level[v] == level[u] + 1:
                    pushed = push(v, avail if avail < cap else cap)
                    if pushed > 0:
                        e[1] -= pushed
                        graph[v][rev_idx][1] += pushed
                        return pushed
                cursor[u] += 1
            return 0

        while sent < total:
            delta = push(source, total - sent)
            if delta == 0:
                break
            sent += delta

    if sent != total:
        return None

    # Independent flow-balance verification on the poset
    balance = list(supply)
    active = 0
    for i, j, edge in arc_edges:
        flow_ij = total - edge[1]
        if not (0 <= flow_ij <= total):
            raise ArithmeticError("Arc flow out of bounds")
        if flow_ij > 0:
            balance[i] -= flow_ij
            balance[j] += flow_ij
            active += 1
    if any(b != 0 for b in balance):
        raise ArithmeticError("Transport flow failed balance check")
    return active


def exact_monotone_dom(mu, nu, arcs, bot_idx, top_idx, scale=MONOTONE_SCALE):
    """Certify mu >=_st nu in exact rational arithmetic via monotone rounding.

    Constructs exact integer measures mu_lo and nu_hi with common total mass T:
      - For i != bot_idx: mu_lo[i] = floor(S_eff * mu[i]) <= S_eff * mu[i],
        and mu_lo[bot_idx] = T - sum_{i != bot_idx} mu_lo[i] >= S_eff * mu[bot_idx].
        Since mass only moves downward to the unique minimum bot_idx, mu >=_st mu_lo / S_eff.
      - For i != top_idx: nu_hi[i] = floor(S_eff * nu[i]) <= S_eff * nu[i],
        and nu_hi[top_idx] = T - sum_{i != top_idx} nu_hi[i] >= S_eff * nu[top_idx].
        Since mass only moves upward to the unique maximum top_idx, nu_hi / S_eff >=_st nu.
    Exact integer Dinic flow from nu_hi - mu_lo along coarsening arcs certifies
    mu_lo / S_eff >=_st nu_hi / S_eff, hence mu >=_st nu with zero rounding gap.
    """
    n = len(mu)
    if len(nu) != n:
        raise ArithmeticError("Distribution length mismatch")
    if any(x < 0 for x in mu) or any(x < 0 for x in nu):
        raise ArithmeticError("Negative probability mass")
    total = sum(mu, Fraction(0))
    if total != sum(nu, Fraction(0)):
        raise ArithmeticError("Total masses disagree")

    # Verify bot_idx is unique minimum and top_idx is unique maximum of the poset
    if len({j for i, j in arcs if i == bot_idx}) != n - 1:
        raise ArithmeticError("bot_idx is not the unique poset minimum")
    if len({i for i, j in arcs if j == top_idx}) != n - 1:
        raise ArithmeticError("top_idx is not the unique poset maximum")

    s_eff = scale * total.denominator
    target_sum = total.numerator * scale
    if total * s_eff != target_sum:
        raise ArithmeticError("Scale consistency error")

    mu_lo = [0] * n
    rem_mu = target_sum
    for i in range(n):
        if i == bot_idx:
            continue
        val = (mu[i].numerator * s_eff) // mu[i].denominator
        if val > mu[i] * s_eff:
            raise ArithmeticError("Floor bound violated on mu")
        mu_lo[i] = val
        rem_mu -= val
    if rem_mu < mu[bot_idx] * s_eff:
        raise ArithmeticError("Bottom slack violated on mu")
    mu_lo[bot_idx] = rem_mu

    nu_hi = [0] * n
    rem_nu = target_sum
    for i in range(n):
        if i == top_idx:
            continue
        val = (nu[i].numerator * s_eff) // nu[i].denominator
        if val > nu[i] * s_eff:
            raise ArithmeticError("Floor bound violated on nu")
        nu_hi[i] = val
        rem_nu -= val
    if rem_nu < nu[top_idx] * s_eff:
        raise ArithmeticError("Top slack violated on nu")
    nu_hi[top_idx] = rem_nu

    supply = [nu_hi[i] - mu_lo[i] for i in range(n)]
    active = dinic_verify_transport(supply, arcs)
    if active is None:
        raise ArithmeticError("Exact stochastic dominance flow does not exist")
    return active


def verify_stage2(p, v, q_ext):
    """Certify that a (q_ext, q_ext, p) up-triangle dominates (v, v, v)."""
    # 5 partitions of {A, B, C}:
    #   0: {A}{B}{C}  (minimum)
    #   1: {A,B}{C}   (the p-edge)
    #   2: {B,C}{A}   (first q_ext-edge)
    #   3: {C,A}{B}   (second q_ext-edge)
    #   4: {A,B,C}    (maximum)
    nu = [
        (1 - v) ** 3,
        v * (1 - v) ** 2,
        v * (1 - v) ** 2,
        v * (1 - v) ** 2,
        3 * v**2 - 2 * v**3,
    ]
    mu = [
        (1 - p) * (1 - q_ext) ** 2,
        p * (1 - q_ext) ** 2,
        q_ext * (1 - p) * (1 - q_ext),
        q_ext * (1 - p) * (1 - q_ext),
        p * q_ext**2 + 2 * p * q_ext * (1 - q_ext) + (1 - p) * q_ext**2,
    ]
    arcs = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 4), (2, 4), (3, 4)]
    return exact_monotone_dom(mu, nu, arcs, bot_idx=0, top_idx=4)


def reflected(orbit):
    return tuple(sorted((a, b, d, c) for a, b, c, d in orbit))


def make_orbit(components, hist, sym12):
    groups = []
    for comp in components:
        blk = (
            int(0 in comp),
            *(hist[i] if i in comp else 0 for i in range(3)),
        )
        if sum(blk) > 1:
            groups.append(blk)
    blks = tuple(sorted(groups))
    return min(blks, reflected(blks)) if sym12 else blks


def can_coarsen(source, target):
    if not source:
        return True
    first, *rest = source
    for i, cap in enumerate(target):
        if all(a <= b for a, b in zip(first, cap)):
            leftover = tuple(b - a for a, b in zip(first, cap))
            if can_coarsen(rest, target[:i] + (leftover,) + target[i + 1:]):
                return True
    return False


def hmass(x, rem, h):
    return prod(
        comb(n, k) * (x**k) * ((1 - x) ** (n - k))
        for n, k in zip(rem, h)
    )


def tri_masses(x):
    q = 1 - x
    return (q**3, x * q**2, x * q**2, x * q**2, 3 * x**2 - 2 * x**3)


def path_histograms_exact(p, rem):
    """Exact infinite-sheet histogram law on pi^{-1}(Delta) given L_+ + L_- >= 2.

    Writing L_+ = 3a + r and L_- = 3b + s (a, b >= 0; r, s in {0, 1, 2}), the
    number of reached copies of vertices (0, 1, 2) is (a+b) + base(r, s) with
    base(r, s) = (1, (r+2)//3 + (s+1)//3, (r+1)//3 + (s+2)//3). Summing the
    exact bivariate geometric series over a, b >= 0 (omitting (a,b)=(0,0) when
    r + s < 2) and inverting by inclusion-exclusion yields exact Fractions.
    """
    q = 1 - p
    residues = [
        (r + s, (1, (r + 2) // 3 + (s + 1) // 3, (r + 1) // 3 + (s + 2) // 3))
        for r, s in product(range(3), repeat=2)
    ]
    weights = {}
    for powers in product(*(range(n + 1) for n in rem)):
        z = (p**3) * (q ** sum(powers))
        geom = Fraction(1, 1) / ((1 - z) ** 2)
        weights[powers] = (q**2) * sum(
            (p**rs)
            * (q ** sum(a * b for a, b in zip(powers, base)))
            * (geom - (1 if rs < 2 else 0))
            for rs, base in residues
        )
    out = []
    for h in product(*(range(n + 1) for n in rem)):
        exp_val = Fraction(0)
        for ot in product(*(range(k + 1) for k in h)):
            powers = tuple(n - k + j for n, k, j in zip(rem, h, ot))
            coeff = ((-1) ** sum(ot)) * prod(comb(k, j) for k, j in zip(h, ot))
            exp_val += coeff * weights[powers]
        mass = exp_val * prod(comb(n, k) for n, k in zip(rem, h))
        if mass < 0:
            raise ArithmeticError("Negative exact lifted path mass")
        out.append((h, mass))
    connected = 3 * p**2 - 2 * p**3
    if sum((m for _, m in out), Fraction(0)) != connected:
        raise ArithmeticError("Lifted path law failed normalization")
    return out


def verify_stage1(p, v, q_ext):
    """Certify the online adaptive multi-entry coupling for all 59 subcases."""
    if not (0 < p < v < q_ext < Fraction(1, 2)):
        raise ArithmeticError("Parameter ordering violated")

    checked = 0
    total_active = 0
    for total_ports in range(2, 13):
        for c0 in range(1, min(4, total_ports) + 1):
            for c1 in range(0, min(4, total_ports - c0) + 1):
                c2 = total_ports - c0 - c1
                if c2 < c1 or c2 > 4:
                    continue
                rem = (c0 - 1, c1, c2)

                # Online dead-0 split feasibility: q_ext - p <= alpha
                alpha = q_ext * ((1 - q_ext) ** (c0 - 1)) * ((1 - v) ** 2)
                if not (0 < q_ext - p <= alpha):
                    raise ArithmeticError(f"Dead-0 split infeasible at {(c0, c1, c2)}")
                scale_dead0 = Fraction(1, 1) - (q_ext - p) / alpha

                sym12 = rem[1] == rem[2]
                hists = tuple(product(*(range(n + 1) for n in rem)))
                states = sorted({
                    make_orbit(conn, h, sym12)
                    for conn, h in product(CONNECTIONS, hists)
                })
                idx = {s: i for i, s in enumerate(states)}
                bot_idx = idx[()]
                top_idx = idx[make_orbit(CONNECTIONS[-1], rem, sym12)]

                arcs = [
                    (i, j)
                    for i, s in enumerate(states)
                    for j, t in enumerate(states)
                    if i != j and (can_coarsen(s, t) or (sym12 and can_coarsen(reflected(s), t)))
                ]

                # Target measure nu_rem_target (total mass = p):
                #   q_ext * nu_open(v, q_ext) minus (q_ext - p) * nu(E_dead0)
                nu = [Fraction(0)] * len(states)
                mv = tri_masses(v)
                for h in hists:
                    pm = hmass(q_ext, rem, h)
                    for ci, (conn, m) in enumerate(zip(CONNECTIONS, mv)):
                        w = q_ext * m * pm
                        if h[0] == 0 and ci in (0, 1):
                            w *= scale_dead0
                        nu[idx[make_orbit(conn, h, sym12)]] += w

                # Physical lifted measure p * mu_open(p) (total mass = p):
                mu = [Fraction(0)] * len(states)
                mp = tri_masses(p)
                for h in hists:
                    pm = hmass(p, rem, h)
                    for conn, m in zip(CONNECTIONS[:-1], mp[:-1]):
                        mu[idx[make_orbit(conn, h, sym12)]] += p * m * pm
                for h, mass in path_histograms_exact(p, rem):
                    mu[idx[make_orbit(CONNECTIONS[-1], h, sym12)]] += p * mass

                if sum(mu, Fraction(0)) != p or sum(nu, Fraction(0)) != p:
                    raise ArithmeticError(f"Mass mismatch at {(c0, c1, c2)}")

                active = exact_monotone_dom(mu, nu, arcs, bot_idx, top_idx)
                checked += 1
                total_active += active

    if checked != 59:
        raise ArithmeticError(f"Expected 59 subcases, verified {checked}")
    return checked, total_active


def enclosure():
    verify_lower_endpoint()
    verify_triangular_supercritical(V_SUPER)
    verify_l7_packing()
    s2_arcs = verify_stage2(P_HI, V_SUPER, Q_EXT)
    subcases, s1_arcs = verify_stage1(P_HI, V_SUPER, Q_EXT)
    log(
        f"Certified [{P_LO}, {P_HI}] "
        f"(L7 packing OK; v={V_SUPER} > 2*sin(pi/18); "
        f"Stage 2: {s2_arcs} arcs; Stage 1: {subcases} subcases, {s1_arcs} active arcs)."
    )
    return P_LO, P_HI


if __name__ == "__main__":
    lo, hi = enclosure()
    print(json.dumps({"interval": [str(lo), str(hi)]}))
