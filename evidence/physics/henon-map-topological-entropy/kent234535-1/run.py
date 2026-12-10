#!/usr/bin/env python3
"""
Certified rigorous upper bound h_top(H|_K) < log 2 for the classical Henon map
H(x, y) = (1 + y - (7/5)*x^2, (3/10)*x).

Mathematical proof outline (100% elementary, zero floating-point trust):
1. Devaney-Nitecki bounding box K subset S = [-2, 2] x [-3/5, 3/5]:
   - If |y| > 3/5 and |x| <= (10/3)|y|, then H^{-1}(x, y) = ((10/3)y, x - 1 + (140/9)y^2)
     satisfies y_{-1} >= |y| + 2 and |x_{-1}| < (10/3) y_{-1}, so y_{-n} -> +infinity.
   - Otherwise, if (x, y) not in S, then |x| > 2 and |y| <= |x|. If x < -2, then
     x' <= x - 3/5 < -2 and |y'| = (3/10)|x| < -x', so x_n -> -infinity. If x > 2,
     then x' < -13/5 < -2 and |y'| < -x', entering the x <= -2 escape cone in 1 step.
   Hence every full bounded orbit lies in S = [-2, 2] x [-3/5, 3/5].

2. Exact rational proof that Henon's quadrilateral Q is strictly forward-trapped:
   H(Q) subset int(Q), certified by checking that all 16 exact rational quadratics
   L_j(H(edge_k(t))) are strictly positive on t in [0, 1] (plus H(0,0) = (1,0) in int(Q)).
   By ergodicity, every ergodic H-invariant Borel probability measure mu on K satisfies
   either mu(Q) = 1 or mu(Q) = 0.

3. Exact rational SCC isolation of K \ Q (measures with mu(Q) = 0):
   Adaptive subdivision of S \ int(Q) to 512 x 256 using exact rational interval arithmetic
   shows that every cell in every non-trivial strongly connected component (SCC) satisfies
   x <= -9/8, where -2*a*x >= 63/20 = 3.15 > 3. By the Mean Value Theorem, any two distinct
   points remaining in {x <= -9/8} separate exponentially forward (>= 2.15^n) or backward
   (>= 9.5^n). Hence S \ int(Q) contains at most one full orbit in its non-trivial SCCs
   (the exterior fixed point p_-), so h_mu(H) = 0 whenever mu(Q) = 0.

4. Exact integer projective-bundle potential certificate on Q (measures with mu(Q) = 1):
   Every ergodic measure mu with mu(Q) = 1 is supported in the union C_Q of non-trivial
   SCCs of Q (computed in exact rational arithmetic). By Ruelle's inequality (since
   |det DH| = 3/10 < 1 implies lambda_2(mu) < 0) and Oseledets' theorem, there exists an
   H_hat-invariant probability measure mu_hat on C_Q x RP^1 with
     h_mu(H) <= max(0, lambda_1(mu)) = int log(||DH(z) u||_inf / ||u||_inf) d mu_hat(z, [u]).
   Covering RP^1 by 2*M = 64 exact rational segments on the L_inf unit square S_inf^1,
   computing the exact rational projective transition graph G_hat and exact rational
   expansion upper bounds M(alpha) = M_num(alpha) / D_M, and verifying in exact int64
   arithmetic (with a priori overflow check) that a strictly positive integer potential
   pi(alpha) satisfies
     M_num(alpha) * pi(beta) * Lambda_den <= D_M * pi(alpha) * Lambda_num
   for every edge (alpha -> beta) in G_hat proves
     exp(lambda_1(mu)) <= Lambda_num / Lambda_den < 2.
   Finally, mpmath.iv.log certifies a rational upper bound u < log 2.
"""

from fractions import Fraction
import json
import sys
import time
import mpmath
import numpy as np


# Exact parameters a = 7/5, b = 3/10
A_FRAC = Fraction(7, 5)
B_FRAC = Fraction(3, 10)

# Henon's 1976 trapping quadrilateral Q (exact rationals, clockwise order)
Q_VERTS = [
    (Fraction(-133, 100), Fraction(42, 100)),
    (Fraction(132, 100), Fraction(133, 1000)),
    (Fraction(1245, 1000), Fraction(-14, 100)),
    (Fraction(-106, 100), Fraction(-5, 10)),
]


def edge_linear_functional(k: int, x: Fraction, y: Fraction) -> Fraction:
    """Linear functional L_k(x, y) > 0 strictly inside Q (clockwise edges P -> R)."""
    px, py = Q_VERTS[k]
    rx, ry = Q_VERTS[(k + 1) % 4]
    return -((rx - px) * (y - py) - (ry - py) * (x - px))


def certify_trapping_quadrilateral() -> None:
    """Exact rational proof that Q is convex, (1, 0) in int(Q), and H(partial Q) subset int(Q)."""
    # Verify Q is strictly convex (non-adjacent vertices strictly satisfy L_k > 0)
    for k in range(4):
        for off in (2, 3):
            vx, vy = Q_VERTS[(k + off) % 4]
            assert edge_linear_functional(k, vx, vy) > 0

    # Verify (1, 0) = H(0, 0) is strictly inside Q
    for j in range(4):
        assert edge_linear_functional(j, Fraction(1), Fraction(0)) > 0

    # Verify all 16 exact rational quadratics L_j(H(edge_k(t))) > 0 on t in [0, 1]
    min_val = None
    for k in range(4):
        px, py = Q_VERTS[k]
        rx, ry = Q_VERTS[(k + 1) % 4]
        dx, dy = rx - px, ry - py
        # x(t) = px + dx*t, y(t) = py + dy*t
        # Hx(t) = (1 + py - a*px^2) + (dy - 2*a*px*dx)*t + (-a*dx^2)*t^2
        # Hy(t) = b*px + (b*dx)*t
        hx0 = 1 + py - A_FRAC * px * px
        hx1 = dy - 2 * A_FRAC * px * dx
        hx2 = -A_FRAC * dx * dx
        hy0 = B_FRAC * px
        hy1 = B_FRAC * dx
        for j in range(4):
            qpx, qpy = Q_VERTS[j]
            qrx, qry = Q_VERTS[(j + 1) % 4]
            # L_j(x, y) = -(qrx - qpx)*(y - qpy) + (qry - qpy)*(x - qpx)
            cx = qry - qpy
            cy = -(qrx - qpx)
            c0_shift = -(qry - qpy) * qpx + (qrx - qpx) * qpy
            c0 = cx * hx0 + cy * hy0 + c0_shift
            c1 = cx * hx1 + cy * hy1
            c2 = cx * hx2
            # Evaluate on [0, 1]
            v0 = c0
            v1 = c0 + c1 + c2
            assert v0 > 0 and v1 > 0, f"Endpoint failed for edge {k}, constraint {j}"
            m = min(v0, v1)
            if c2 > 0:
                t_star = -c1 / (2 * c2)
                if 0 < t_star < 1:
                    vs = c0 + c1 * t_star + c2 * t_star * t_star
                    assert vs > 0, f"Interior minimum failed for edge {k}, constraint {j}"
                    m = min(m, vs)
            min_val = m if min_val is None else min(min_val, m)
    print(f"Certified H(Q) subset int(Q) in exact rational arithmetic (min margin = {float(min_val):.6e})", file=sys.stderr)


def cell_strictly_inside_Q(x0: Fraction, x1: Fraction, y0: Fraction, y1: Fraction) -> bool:
    for px in (x0, x1):
        for py in (y0, y1):
            for j in range(4):
                if edge_linear_functional(j, px, py) <= 0:
                    return False
    return True


def cell_intersects_Q(x0: Fraction, x1: Fraction, y0: Fraction, y1: Fraction) -> bool:
    for j in range(4):
        if all(edge_linear_functional(j, px, py) < 0 for px in (x0, x1) for py in (y0, y1)):
            return False
    return True


def tarjan_scc(n: int, adj: list[list[int]]) -> list[list[int]]:
    index = 0
    indices = [-1] * n
    lowlink = [0] * n
    on_stack = [False] * n
    stack: list[int] = []
    sccs: list[list[int]] = []
    for start in range(n):
        if indices[start] != -1:
            continue
        call_stack = [(start, 0)]
        indices[start] = lowlink[start] = index
        index += 1
        stack.append(start)
        on_stack[start] = True
        while call_stack:
            v, ei = call_stack[-1]
            if ei < len(adj[v]):
                call_stack[-1] = (v, ei + 1)
                w = adj[v][ei]
                if indices[w] == -1:
                    indices[w] = lowlink[w] = index
                    index += 1
                    stack.append(w)
                    on_stack[w] = True
                    call_stack.append((w, 0))
                elif on_stack[w]:
                    if indices[w] < lowlink[v]:
                        lowlink[v] = indices[w]
            else:
                call_stack.pop()
                if call_stack:
                    p = call_stack[-1][0]
                    if lowlink[v] < lowlink[p]:
                        lowlink[p] = lowlink[v]
                if lowlink[v] == indices[v]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack[w] = False
                        comp.append(w)
                        if w == v:
                            break
                    sccs.append(comp)
    return sccs


def floor_div_exact(num: int, den: int) -> int:
    """Exact floor(num / den) for den > 0."""
    return num // den


def ceil_div_exact(num: int, den: int) -> int:
    """Exact ceil(num / den) for den > 0."""
    return -((-num) // den)


def exact_xy_image_indices(ix: int, iy: int, Nx: int, Ny: int) -> tuple[int, int, int, int]:
    """
    Exact integer computation of all grid indices (tx, ty) in [0, Nx-1] x [0, Ny-1]
    whose closed rectangle intersects H([x0, x1] x [y0, y1]) on S = [-2, 2] x [-3/5, 3/5].

    Grid coordinates:
      x = -2 + 4*ix/Nx  =>  X = 2*ix - Nx in [-Nx, Nx], x = 2*X / Nx
      y = -3/5 + 6*iy/(5*Ny) => Y = 2*iy - Ny in [-Ny, Ny], y = 3*Y / (5*Ny)
    Image:
      nx = 1 + y - (7/5)*x^2
      ny = (3/10)*x = 3*X / (5*Nx)
    Target index tx satisfies:
      -2 + 4*tx/Nx <= nx <= -2 + 4*(tx+1)/Nx
      <=> tx <= (nx + 2)*Nx / 4  and  tx + 1 >= (nx + 2)*Nx / 4.
    For closed-cell intersection with [nx0, nx1]:
      tx_min = ceil((nx0 + 2)*Nx / 4) - 1   (or floor if strictly inside; using floor(nx0) and floor(nx1)
      with exact boundary check: a closed cell [tx, tx+1] intersects [u0, u1] iff tx <= u1 and tx + 1 >= u0,
      i.e., ceil(u0) - 1 <= tx <= floor(u1)!).
    """
    # X in [X0, X1] where x = 2*X / Nx
    X0, X1 = 2 * ix - Nx, 2 * ix + 2 - Nx
    # Y in [Y0, Y1] where y = 3*Y / (5*Ny)
    Y0, Y1 = 2 * iy - Ny, 2 * iy + 2 - Ny

    # X^2 in [X2_min, X2_max]
    if X0 <= 0 <= X1:
        X2_min = 0
        X2_max = max(X0 * X0, X1 * X1)
    else:
        a0, a1 = X0 * X0, X1 * X1
        X2_min, X2_max = (a0, a1) if a0 <= a1 else (a1, a0)

    # u = (nx + 2) * Nx / 4 = (3 + 3*Y/(5*Ny) - (7/5)*(4*X^2/Nx^2)) * Nx / 4
    # Multiply by common positive denominator D_x = 20 * Nx * Ny:
    #   u * D_x = 15 * Nx^2 * Ny + 3 * Y * Nx^2 - 28 * X^2 * Ny
    D_x = 20 * Nx * Ny
    u0_num = 15 * Nx * Nx * Ny + 3 * Y0 * Nx * Nx - 28 * X2_max * Ny
    u1_num = 15 * Nx * Nx * Ny + 3 * Y1 * Nx * Nx - 28 * X2_min * Ny

    # Closed cell [tx, tx+1] intersects [u0, u1] iff tx >= ceil(u0) - 1 and tx <= floor(u1)
    tx0 = max(0, ceil_div_exact(u0_num, D_x) - 1)
    tx1 = min(Nx - 1, floor_div_exact(u1_num, D_x))

    # v = (ny + 3/5) * (5*Ny) / 6 = (3*X/(5*Nx) + 3/5) * 5*Ny / 6 = (X + Nx) * Ny / (2 * Nx)
    D_y = 2 * Nx
    v0_num = (X0 + Nx) * Ny
    v1_num = (X1 + Nx) * Ny
    ty0 = max(0, ceil_div_exact(v0_num, D_y) - 1)
    ty1 = min(Ny - 1, floor_div_exact(v1_num, D_y))

    return tx0, tx1, ty0, ty1


def run_exact_scc_subdivision(mode: str, levels: int = 6):
    """Exact rational adaptive SCC subdivision on S = [-2, 2] x [-3/5, 3/5]."""
    Nx, Ny = 16, 8
    cells = [(ix, iy) for ix in range(Nx) for iy in range(Ny)]
    for level in range(levels):
        # Filter by exact rational region Q
        filtered = []
        for ix, iy in cells:
            x0 = Fraction(-2) + Fraction(4 * ix, Nx)
            x1 = Fraction(-2) + Fraction(4 * (ix + 1), Nx)
            y0 = Fraction(-3, 5) + Fraction(6 * iy, 5 * Ny)
            y1 = Fraction(-3, 5) + Fraction(6 * (iy + 1), 5 * Ny)
            if mode == "outside_Q":
                if not cell_strictly_inside_Q(x0, x1, y0, y1):
                    filtered.append((ix, iy))
            else:
                if cell_intersects_Q(x0, x1, y0, y1):
                    filtered.append((ix, iy))
        cells = filtered
        cell_id = {c: i for i, c in enumerate(cells)}
        n = len(cells)
        adj: list[list[int]] = [[] for _ in range(n)]
        has_self = [False] * n
        for i, (ix, iy) in enumerate(cells):
            tx0, tx1, ty0, ty1 = exact_xy_image_indices(ix, iy, Nx, Ny)
            for tx in range(tx0, tx1 + 1):
                for ty in range(ty0, ty1 + 1):
                    j = cell_id.get((tx, ty))
                    if j is not None:
                        adj[i].append(j)
                        if j == i:
                            has_self[i] = True
        sccs = tarjan_scc(n, adj)
        nontriv = [c for c in sccs if len(c) > 1 or has_self[c[0]]]
        if level == levels - 1:
            surv = [cells[i] for comp in nontriv for i in comp]
            return surv, nontriv, Nx, Ny
        new_cells = []
        for comp in nontriv:
            for i in comp:
                ix, iy = cells[i]
                for ddx in (0, 1):
                    for ddy in (0, 1):
                        new_cells.append((2 * ix + ddx, 2 * iy + ddy))
        cells = new_cells
        Nx *= 2
        Ny *= 2


def exact_angle_bins_and_norm(ix: int, Nx: int, k: int, M_ang: int, D_M: int) -> tuple[list[int], int]:
    """
    100% exact integer projective transition and L_inf expansion upper bound M_num (denom D_M)
    for x in [x0, x1] (where x0 = -2 + 4*ix/Nx) and angle bin k in 0..2*M_ang-1 on S_inf^1.
    """
    x0 = Fraction(-2) + Fraction(4 * ix, Nx)
    x1 = Fraction(-2) + Fraction(4 * (ix + 1), Nx)
    dt = Fraction(2, M_ang)

    if k < M_ang:
        t0 = Fraction(-1) + k * dt
        t1 = Fraction(-1) + (k + 1) * dt
        vx_min = -2 * A_FRAC * x1 + t0
        vx_max = -2 * A_FRAC * x0 + t1
        vy_min = B_FRAC
        vy_max = B_FRAC
    else:
        k2 = k - M_ang
        t0 = Fraction(-1) + k2 * dt
        t1 = Fraction(-1) + (k2 + 1) * dt
        prods = [-2 * A_FRAC * x0 * t0, -2 * A_FRAC * x0 * t1,
                 -2 * A_FRAC * x1 * t0, -2 * A_FRAC * x1 * t1]
        vx_min = min(prods) + 1
        vx_max = max(prods) + 1
        vy_min = B_FRAC * t0
        vy_max = B_FRAC * t1

    M_val = max(abs(vx_min), abs(vx_max), abs(vy_min), abs(vy_max))
    M_scaled = M_val * D_M
    assert M_scaled.denominator == 1, f"D_M={D_M} does not clear denominator of {M_val}"
    M_num = int(M_scaled.numerator)

    bins: list[int] = []

    def add_pos_den(num_min: Fraction, num_max: Fraction, den_min: Fraction, den_max: Fraction, offset: int) -> None:
        if den_max <= 0:
            return
        if den_min <= 0:
            rmin = None if num_min < 0 else (num_min / den_max)
            rmax = None if num_max > 0 else (num_max / den_max)
        else:
            rmin = min(num_min / den_min, num_min / den_max)
            rmax = max(num_max / den_min, num_max / den_max)
        r0 = Fraction(-1) if (rmin is None or rmin < -1) else rmin
        r1 = Fraction(1) if (rmax is None or rmax > 1) else rmax
        if r0 <= r1:
            # Closed bin [b, b+1] intersects [u0, u1] where u = (r + 1)/dt = (r + 1)*M_ang/2
            u0 = (r0 + 1) * M_ang / 2
            u1 = (r1 + 1) * M_ang / 2
            b0 = max(0, ceil_div_exact(u0.numerator, u0.denominator) - 1)
            b1 = min(M_ang - 1, floor_div_exact(u1.numerator, u1.denominator))
            bins.extend(range(offset + b0, offset + b1 + 1))

    add_pos_den(vy_min, vy_max, vx_min, vx_max, 0)
    add_pos_den(-vy_max, -vy_min, -vx_max, -vx_min, 0)
    add_pos_den(vx_min, vx_max, vy_min, vy_max, M_ang)
    add_pos_den(-vx_max, -vx_min, -vy_max, -vy_min, M_ang)

    return sorted(set(bins)), M_num


def main() -> None:
    t0 = time.time()

    # Step 1: Certify H(Q) subset int(Q) in exact rational arithmetic
    certify_trapping_quadrilateral()

    # Step 2: Certify that all non-trivial SCCs in S \ int(Q) lie in {x <= -9/8}
    out_cells, out_sccs, Nx, Ny = run_exact_scc_subdivision("outside_Q", levels=6)
    max_x_out = max(Fraction(-2) + Fraction(4 * (ix + 1), Nx) for ix, _ in out_cells)
    assert max_x_out <= Fraction(-9, 8), f"Unexpected exterior SCC cell with x > -9/8: {max_x_out}"
    # Verify exact MVT hyperbolicity constants on {x <= -9/8}:
    # -2*a*x >= (14/5)*(9/8) = 63/20 = 3.15 > 3 => forward factor >= 2.15 > 1, backward >= 2.85*(10/3) = 9.5 > 1
    assert -2 * A_FRAC * max_x_out >= Fraction(63, 20)
    print(f"Certified outside_Q SCCs ({len(out_cells)} cells, {len(out_sccs)} SCCs): "
          f"all x <= {max_x_out} (-2ax >= {float(-2*A_FRAC*max_x_out):.3f} > 3) [{time.time()-t0:.2f}s]", file=sys.stderr)

    # Step 3: Exact rational SCC cover of Q
    surv_cells, in_sccs, Nx, Ny = run_exact_scc_subdivision("inside_Q", levels=6)
    surv_id = {c: i for i, c in enumerate(surv_cells)}
    n_xy = len(surv_cells)
    print(f"Certified inside_Q SCCs ({n_xy} cells, {len(in_sccs)} SCCs) at {Nx}x{Ny} [{time.time()-t0:.2f}s]", file=sys.stderr)

    # Step 4: Exact rational projective bundle transition graph on C_Q x S_inf^1
    M_ang = 32
    n_ang = 2 * M_ang  # 64 bins
    # Common denominator D_M for M(alpha): x has denom 128, a=7/5, t has denom 16 (2/32=1/16), b=3/10
    # 2*a*x*t has denom dividing 5 * 64 * 16 = 5120; multiply by 2 for b=3/10 -> D_M = 10240
    D_M = 10240

    ix_set = sorted(set(ix for ix, _ in surv_cells))
    ang_trans = {ix: [exact_angle_bins_and_norm(ix, Nx, k, M_ang, D_M) for k in range(n_ang)] for ix in ix_set}

    n_nodes = n_xy * n_ang
    edges_u_list: list[int] = []
    edges_v_list: list[int] = []
    edges_mnum_list: list[int] = []

    for i, (ix, iy) in enumerate(surv_cells):
        tx0, tx1, ty0, ty1 = exact_xy_image_indices(ix, iy, Nx, Ny)
        xy_targets = [surv_id[(tx, ty)] for tx in range(tx0, tx1 + 1)
                      for ty in range(ty0, ty1 + 1) if (tx, ty) in surv_id]
        assert len(xy_targets) >= 1
        at = ang_trans[ix]
        for k in range(n_ang):
            tbins, mnum = at[k]
            assert len(tbins) >= 1
            u_node = i * n_ang + k
            for j_xy in xy_targets:
                base_v = j_xy * n_ang
                for kb in tbins:
                    edges_u_list.append(u_node)
                    edges_v_list.append(base_v + kb)
                    edges_mnum_list.append(mnum)

    edges_u = np.array(edges_u_list, dtype=np.int32)
    edges_v = np.array(edges_v_list, dtype=np.int32)
    edges_mnum = np.array(edges_mnum_list, dtype=np.int64)
    edges_lw = np.log(edges_mnum.astype(np.float64) / float(D_M))
    print(f"Exact projective graph: {n_nodes} nodes, {len(edges_u)} edges [{time.time()-t0:.2f}s]", file=sys.stderr)

    # Step 5: Compute potential V(alpha) via floating-point value iteration (untrusted oracle)
    V = np.zeros(n_nodes, dtype=np.float64)
    for it in range(1, 51):
        vals = edges_lw + V[edges_v]
        V_new = np.full(n_nodes, -1e9, dtype=np.float64)
        np.maximum.at(V_new, edges_u, vals)
        valid = V_new > -1e8
        if it % 10 == 0:
            ub_f = float(np.max(V_new[valid] - V[valid]))
            print(f"  val-iter {it:2d}: flt h <= {ub_f:.6f} (exp={np.exp(ub_f):.6f}) [{time.time()-t0:.2f}s]", file=sys.stderr)
        V = V_new - np.min(V_new[valid])

    # Convert exp(V) to strictly positive exact int64 multiplicative potential pi in [1, pi_scale]
    V_shift = V - np.max(V)
    pi_scale = 10**8
    pi_int = np.maximum(np.int64(1), np.rint(np.exp(V_shift) * pi_scale).astype(np.int64))
    assert np.all(pi_int >= 1) and int(np.max(pi_int)) <= pi_scale

    # Exact int64 verification of Lambda = max_{(u->v)} (M_num(u) * pi(v)) / (D_M * pi(u))
    max_mnum = int(np.max(edges_mnum))
    assert max_mnum * pi_scale < (1 << 62), "Potential int64 overflow in numerator"
    assert D_M * pi_scale < (1 << 62), "Potential int64 overflow in denominator"

    num_arr = edges_mnum * pi_int[edges_v]
    den_arr = np.int64(D_M) * pi_int[edges_u]
    # Find argmax in float64, then verify exact inequality for ALL edges in exact int64!
    ratios_flt = num_arr.astype(np.float64) / den_arr.astype(np.float64)
    idx_max = int(np.argmax(ratios_flt))
    # Choose a clean rational Lambda = Lambda_num / Lambda_den >= max ratio
    Lambda_den = 10**5
    Lambda_num = int(np.ceil(ratios_flt[idx_max] * Lambda_den)) + 1
    assert max_mnum * pi_scale * Lambda_den < (1 << 62)
    assert D_M * pi_scale * Lambda_num < (1 << 62)

    # Tighten Lambda_num down to exact integer ceiling over ALL edges
    while True:
        lhs = num_arr * np.int64(Lambda_den)
        rhs = den_arr * np.int64(Lambda_num)
        if bool(np.all(lhs <= rhs)):
            if bool(np.all(num_arr * np.int64(Lambda_den) <= den_arr * np.int64(Lambda_num - 1))):
                Lambda_num -= 1
            else:
                break
        else:
            Lambda_num += 1

    # Final irrefutable exact int64 assertion over every edge in G_hat
    assert bool(np.all(num_arr * np.int64(Lambda_den) <= den_arr * np.int64(Lambda_num)))
    Lambda_frac = Fraction(Lambda_num, Lambda_den)
    assert Lambda_frac < 2, f"Bound {Lambda_frac} is not < 2!"
    print(f"Certified exact multiplicative bound: exp(h) <= {Lambda_frac} ({float(Lambda_frac):.6f} < 2)", file=sys.stderr)

    # Step 6: Rigorous interval-arithmetic upper bound on log(Lambda_frac) via mpmath.iv
    mpmath.iv.dps = 50
    log_iv = mpmath.iv.log(mpmath.iv.mpf(Lambda_frac.numerator) / mpmath.iv.mpf(Lambda_frac.denominator))
    # Extract rigorous rational upper endpoint at 8 decimal places
    D_out = 10**8
    hi_int = int(float(log_iv.b) * D_out)
    while not (mpmath.iv.mpf(hi_int) / mpmath.iv.mpf(D_out) >= log_iv.b):
        hi_int += 1
    assert mpmath.iv.mpf(hi_int) / mpmath.iv.mpf(D_out) >= log_iv
    assert mpmath.iv.mpf(hi_int) / mpmath.iv.mpf(D_out) < mpmath.iv.log(2)

    hi_str = f"{hi_int // D_out}.{hi_int % D_out:08d}"
    lo_str = "0"
    print(f"Certified exact interval: [{lo_str}, {hi_str}] < log(2) in {time.time()-t0:.2f}s", file=sys.stderr)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
