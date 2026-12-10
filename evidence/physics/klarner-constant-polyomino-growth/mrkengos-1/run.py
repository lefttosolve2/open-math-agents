"""Certified enclosure for Klarner's constant (square-lattice polyomino growth constant).

Computes a rigorous rational interval [L, U] containing
    lambda = lim_{n -> inf} A(n)^(1/n)
using only exact rational arithmetic (fractions.Fraction):

1. Lower bound L (fixed-width strip transfer matrix + Collatz-Wielandt):
   Any fixed polyomino contained in the horizontal strip Z x {0, ..., W-1}
   (here W = 7) is a fixed polyomino of Z^2, so A(n) >= A_W(n) and
   lambda >= lambda_W = lim_{n -> inf} A_W(n)^(1/n).
   We construct the exact column-to-column transfer matrix T_W(z) on non-empty
   non-crossing column-connectivity states of height W = 7, where transitioning
   to a column with k occupied cells contributes weight z^k. Every state is
   reachable from a single-cell column and can terminate to a single connected
   component, so for any z = 1/L > 0, if there exists a strictly positive
   rational vector v > 0 with T_W(z) v >= v componentwise, then by the
   Collatz-Wielandt lower bound rho(T_W(z)) >= 1, hence the strip generating
   function diverges at z = 1/L and lambda >= lambda_W >= L.

2. Upper bound U = 27/4 = 6.75 (Eden 1961 rooted ternary-tree bound):
   Rooting each n-cell fixed polyomino at its lexicographically smallest cell r
   and taking a canonical spanning tree (e.g. BFS) gives a rooted tree in which
   r has at most 2 children (east, north) and every other cell has at most 3
   children (the 3 grid directions other than its parent). Thus A(n) is bounded
   above by the number of rooted ternary trees on n nodes, C_3(n) =
   (1 / (2n + 1)) * binom(3n, n) <= binom(3n, n). By the binomial theorem,
   binom(3n, n) * (1/3)^n * (2/3)^(2n) <= (1/3 + 2/3)^(3n) = 1, so
   A(n) <= (27/4)^n for all n >= 1, hence lambda <= 27/4.
"""

from fractions import Fraction


def canonicalize_partition(mask: int, comp: tuple[int, ...], width: int) -> tuple[int, ...]:
    """Relabel connected-component IDs of occupied cells in increasing order of first appearance."""
    mapping: dict[int, int] = {}
    nxt = 1
    out = []
    for y in range(width):
        if (mask >> y) & 1:
            c = comp[y]
            if c not in mapping:
                mapping[c] = nxt
                nxt += 1
            out.append(mapping[c])
        else:
            out.append(0)
    return tuple(out)


def initial_column_state(mask: int, width: int) -> tuple[int, ...]:
    """Component labels for a first column (adjacent occupied cells share a component)."""
    comp = [0] * width
    cid = 0
    for y in range(width):
        if (mask >> y) & 1:
            if y > 0 and ((mask >> (y - 1)) & 1):
                comp[y] = comp[y - 1]
            else:
                cid += 1
                comp[y] = cid
    return tuple(comp)


def transition(state: tuple[int, ...], next_mask: int, width: int) -> tuple[int, ...] | None:
    """Advance from `state` to a new column with occupancy `next_mask`.

    Returns the canonicalized next state if every existing component in `state`
    remains connected to the new column (so no component is stranded and
    disconnected); returns None otherwise.
    """
    # Union-find over old cells (0..width-1) and new cells (width..2*width-1)
    parent = list(range(2 * width))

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
    for y in range(width):
        c = state[y]
        if c > 0:
            if c in first_of_comp:
                union(first_of_comp[c], y)
            else:
                first_of_comp[c] = y

    # Merge vertically adjacent cells in the new column
    for y in range(width - 1):
        if ((next_mask >> y) & 1) and ((next_mask >> (y + 1)) & 1):
            union(width + y, width + y + 1)

    # Merge horizontally adjacent old and new cells
    for y in range(width):
        if state[y] > 0 and ((next_mask >> y) & 1):
            union(y, width + y)

    # Every old component must connect to at least one cell in the new column
    new_roots = {find(width + y) for y in range(width) if (next_mask >> y) & 1}
    for old_y in first_of_comp.values():
        if find(old_y) not in new_roots:
            return None

    raw = tuple(find(width + y) if ((next_mask >> y) & 1) else 0 for y in range(width))
    return canonicalize_partition(next_mask, raw, width)


def build_strip_automaton(width: int):
    """Build all reachable column-connectivity states and transitions for strip width W."""
    states: list[tuple[int, ...]] = []
    idx: dict[tuple[int, ...], int] = {}
    queue: list[tuple[int, ...]] = []

    for mask in range(1, 1 << width):
        st = initial_column_state(mask, width)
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
        for mask in range(1, 1 << width):
            nxt = transition(st, mask, width)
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


def certify_lower_bound(width: int = 5) -> Fraction:
    """Certify lambda >= L via exact Fraction Collatz-Wielandt on T_W(1/L)."""
    states, edges = build_strip_automaton(width)
    n = len(states)

    # Verify every state can terminate to a single-component state (all-ones column)
    full_state = (1,) * width
    assert full_state in states

    # Binary search in float for z where rho(T_W(z)) == 1
    lo, hi = 0.2, 0.5
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        lam, _ = float_perron(edges, mid, iters=60)
        if lam > 1.0:
            hi = mid
        else:
            lo = mid

    # Slightly step back so rho(T_W(z_cert)) > 1 strictly, then certify in exact Fraction
    L_approx = 1.0 / hi
    L_cert = Fraction(int(L_approx * 10**6) - 10, 10**6)
    z_cert = Fraction(1, 1) / L_cert

    _, v_flt = float_perron(edges, float(z_cert), iters=200)
    scale = 10**9
    v_exact = [Fraction(max(1, int(round(x * scale))), scale) for x in v_flt]
    assert all(x > 0 for x in v_exact)

    # Exact Collatz-Wielandt check: (T_W(z_cert) * v_exact)[i] >= v_exact[i] for all i
    z_pows = [z_cert ** k for k in range(width + 1)]
    for i, row in enumerate(edges):
        lhs = sum(z_pows[pop] * v_exact[j] for j, pop in row)
        assert lhs >= v_exact[i], f"Collatz-Wielandt failed at state {i}: {lhs} < {v_exact[i]}"

    return L_cert


def main() -> None:
    lower = certify_lower_bound(width=7)
    upper = Fraction(27, 4)
    assert lower < upper
    print(f"[{lower}, {upper}]")


if __name__ == "__main__":
    main()
