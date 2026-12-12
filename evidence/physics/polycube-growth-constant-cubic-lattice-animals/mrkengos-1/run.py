"""Certified enclosure for the 3D polycube growth constant (simple cubic lattice animals).

Computes a rigorous rational interval [L, U] containing
    lambda_3 = lim_{n -> inf} A_3(n)^(1/n)
using only exact rational arithmetic (fractions.Fraction):

1. Lower bound L (2 x 3 x inf tube transfer matrix + Collatz-Wielandt):
   Any fixed polycube contained in the tube Z x {0, 1} x {0, 1, 2} (cross-section
   2 x 3 = 6 cells) is a fixed polycube of Z^3, so A_3(n) >= A_{2x3}(n) and
   lambda_3 >= lambda_{2x3} = lim_{n -> inf} A_{2x3}(n)^(1/n).
   We construct the exact slice-to-slice transfer matrix T(z) on reachable
   non-empty cross-section connectivity states of the 2 x 3 grid, where
   transitioning to a slice with k occupied cells contributes weight z^k and
   transitions are allowed iff every existing component connects to at least one
   cell of the new slice. Every state can terminate to a single connected
   component (via the all-ones slice). For z_cert = 1 / L, we verify in exact
   Fraction arithmetic that (T(z_cert) * v)[i] >= v[i] for a strictly positive
   rational vector v > 0; by the Collatz-Wielandt lower bound, rho(T(z_cert)) >= 1,
   so the tube generating function diverges at z_cert and lambda_3 >= lambda_{2x3} >= L.

2. Upper bound U = 3125/256 = 12.20703125 (Eden 5-ary rooted-tree bound):
   Rooting each n-cell fixed polycube at its lexicographically smallest cell r
   and taking a canonical spanning tree (e.g. BFS) gives a rooted tree in which
   r has at most 3 children (+x, +y, +z) and every other cell has at most 5
   children (the 5 face-adjacent directions other than its parent). Thus A_3(n)
   is bounded above by the number of rooted 5-ary trees on n nodes,
   C_5(n) = (1 / (4n + 1)) * binom(5n, n) <= binom(5n, n). By the binomial
   theorem, binom(5n, n) * (1/5)^n * (4/5)^(4n) <= (1/5 + 4/5)^(5n) = 1, so
   A_3(n) <= (3125/256)^n for all n >= 1, hence lambda_3 <= 3125/256.
"""

from fractions import Fraction


def slice_neighbors(ny: int, nz: int) -> list[tuple[int, int]]:
    """Undirected face-adjacency edges inside an ny x nz cross-section slice."""
    edges = []
    for y in range(ny):
        for z in range(nz):
            u = y * nz + z
            if y + 1 < ny:
                edges.append((u, (y + 1) * nz + z))
            if z + 1 < nz:
                edges.append((u, y * nz + (z + 1)))
    return edges


def canonicalize_partition(mask: int, comp: tuple[int, ...], m: int) -> tuple[int, ...]:
    """Relabel connected-component IDs of occupied cells in increasing order of first appearance."""
    mapping: dict[int, int] = {}
    nxt = 1
    out = []
    for u in range(m):
        if (mask >> u) & 1:
            c = comp[u]
            if c not in mapping:
                mapping[c] = nxt
                nxt += 1
            out.append(mapping[c])
        else:
            out.append(0)
    return tuple(out)


def initial_slice_state(mask: int, m: int, intra_edges: list[tuple[int, int]]) -> tuple[int, ...]:
    """Component labels for a first cross-section slice."""
    parent = list(range(m))

    def find(a: int) -> int:
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for u, v in intra_edges:
        if ((mask >> u) & 1) and ((mask >> v) & 1):
            ru, rv = find(u), find(v)
            if ru != rv:
                parent[rv] = ru

    raw = tuple(find(u) if ((mask >> u) & 1) else 0 for u in range(m))
    return canonicalize_partition(mask, raw, m)


def transition(
    state: tuple[int, ...],
    next_mask: int,
    m: int,
    intra_edges: list[tuple[int, int]],
) -> tuple[int, ...] | None:
    """Advance from `state` to a new slice with occupancy `next_mask`."""
    parent = list(range(2 * m))

    def find(a: int) -> int:
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def union(a: int, b: int) -> None:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[rb] = ra

    # Merge old cells that already share a component
    first_of_comp: dict[int, int] = {}
    for u in range(m):
        c = state[u]
        if c > 0:
            if c in first_of_comp:
                union(first_of_comp[c], u)
            else:
                first_of_comp[c] = u

    # Merge face-adjacent cells inside the new slice
    for u, v in intra_edges:
        if ((next_mask >> u) & 1) and ((next_mask >> v) & 1):
            union(m + u, m + v)

    # Merge x-adjacent cells between old and new slice
    for u in range(m):
        if state[u] > 0 and ((next_mask >> u) & 1):
            union(u, m + u)

    # Every old component must connect to at least one cell in the new slice
    new_roots = {find(m + u) for u in range(m) if (next_mask >> u) & 1}
    for old_u in first_of_comp.values():
        if find(old_u) not in new_roots:
            return None

    raw = tuple(find(m + u) if ((next_mask >> u) & 1) else 0 for u in range(m))
    return canonicalize_partition(next_mask, raw, m)


def build_tube_automaton(ny: int, nz: int):
    """Build all reachable slice-connectivity states and transitions for an ny x nz tube."""
    m = ny * nz
    intra_edges = slice_neighbors(ny, nz)
    states: list[tuple[int, ...]] = []
    idx: dict[tuple[int, ...], int] = {}
    queue: list[tuple[int, ...]] = []

    for mask in range(1, 1 << m):
        st = initial_slice_state(mask, m, intra_edges)
        if st not in idx:
            idx[st] = len(states)
            states.append(st)
            queue.append(st)

    edges: list[list[tuple[int, int]]] = []
    q_pos = 0
    while q_pos < len(queue):
        st = queue[q_pos]
        q_pos += 1
        row_edges: list[tuple[int, int]] = []
        for mask in range(1, 1 << m):
            nxt = transition(st, mask, m, intra_edges)
            if nxt is not None:
                if nxt not in idx:
                    idx[nxt] = len(states)
                    states.append(nxt)
                    queue.append(nxt)
                row_edges.append((idx[nxt], mask.bit_count()))
        edges.append(row_edges)

    return states, edges


def float_perron(edges: list[list[tuple[int, int]]], z: float, iters: int = 80) -> tuple[float, list[float]]:
    """Approximate Perron eigenvalue and positive eigenvector via power iteration."""
    n = len(edges)
    v = [1.0] * n
    lam = 1.0
    for _ in range(iters):
        w = [0.0] * n
        for i, row in enumerate(edges):
            s = 0.0
            for j, pop in row:
                s += (z ** pop) * v[j]
            w[i] = s
        lam = max(w)
        v = [x / lam for x in w]
    return lam, v


def certify_lower_bound(ny: int = 2, nz: int = 3) -> Fraction:
    """Certify lambda_3 >= L via exact Fraction Collatz-Wielandt on T_{ny x nz}(1/L)."""
    m = ny * nz
    states, edges = build_tube_automaton(ny, nz)

    full_state = (1,) * m
    assert full_state in states

    lo, hi = 0.1, 0.5
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        lam, _ = float_perron(edges, mid, iters=60)
        if lam > 1.0:
            hi = mid
        else:
            lo = mid

    L_approx = 1.0 / hi
    L_cert = Fraction(int(L_approx * 10**6) - 10, 10**6)
    z_cert = Fraction(1, 1) / L_cert

    _, v_flt = float_perron(edges, float(z_cert), iters=200)
    scale = 10**9
    v_exact = [Fraction(max(1, int(round(x * scale))), scale) for x in v_flt]
    assert all(x > 0 for x in v_exact)

    z_pows = [z_cert ** k for k in range(m + 1)]
    for i, row in enumerate(edges):
        lhs = sum(z_pows[pop] * v_exact[j] for j, pop in row)
        assert lhs >= v_exact[i], f"Collatz-Wielandt failed at state {i}: {lhs} < {v_exact[i]}"

    return L_cert


def main() -> None:
    lower = certify_lower_bound(ny=2, nz=3)
    upper = Fraction(3125, 256)
    assert lower < upper
    print(f"[{lower}, {upper}]")


if __name__ == "__main__":
    main()
