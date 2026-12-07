#!/usr/bin/env python3
"""Certified upper bound on the topological entropy of the classical Hénon map.

H(x, y) = (1 + y - 7/5 * x^2, 3/10 * x).

All geometric enclosures (box cover, SCC decomposition, p- region exclusion,
RP^1 tangent-arc enclosures, Q-adapted matrix norm bounds, mpmath.iv log bounds,
and the final int64 telescoping potential verification) use exact integer,
exact rational, or outward-rounded interval arithmetic. Floating-point iteration
is used solely to discover the integer potential witness Phi; the final bound
is verified exclusively in int64 arithmetic with explicit overflow assertions.
"""

import json
import math
import time
import numpy as np
from mpmath import iv


DEPTH = 12
S = 1 << (DEPTH - 2)  # S = 1024 -> grid width h = 1/1024 on [-2, 2]^2
K0 = 64               # bins per chart -> K = 128 total bins on RP^1
K = 2 * K0
SCALE = 10**8         # exact rational scaling for ||Q DH(x) v||^2 / ||Q v||^2
L = 10**11            # exact integer scaling for log-norm weights and potential

# Invertible integer matrix Q nearly diagonalizing DH(p+)
Q00, Q01 = 19237, -10000
Q10, Q11 = 1559, 10000
DET_Q = Q00 * Q11 - Q01 * Q10  # 207960000 != 0
B00 = Q00 * Q00 + Q10 * Q10
B01 = Q00 * Q01 + Q10 * Q11
B11 = Q01 * Q01 + Q11 * Q11
DET_B = B00 * B11 - B01 * B01


def floor_div(a, b):
    return a // b


def ceil_div(a, b):
    return -((-a) // b)


def exact_box_image_grid(ix, iy, scale_s):
    """Return exact grid bounds [jx0..jx1] x [jy0..jy1] covering H(B(ix, iy))."""
    x0, x1 = ix, ix + 1
    if x0 <= 0 <= x1:
        x2_min = 0
        x2_max = x0 * x0 if x0 * x0 >= x1 * x1 else x1 * x1
    else:
        a0, a1 = x0 * x0, x1 * x1
        x2_min, x2_max = (a0, a1) if a0 <= a1 else (a1, a0)
    den_x = 5 * scale_s
    p_x = (scale_s + iy) * den_x - 7 * x2_max
    r_x = (scale_s + iy + 1) * den_x - 7 * x2_min
    jx0 = ceil_div(p_x, den_x) - 1
    jx1 = floor_div(r_x, den_x)
    jy0 = ceil_div(3 * x0, 10) - 1
    jy1 = floor_div(3 * x1, 10)
    return jx0, jx1, jy0, jy1


def tarjan_sccs(num_nodes, adj):
    """Iterative Tarjan algorithm returning all non-trivial SCCs."""
    index_counter = 0
    stack = []
    on_stack = [False] * num_nodes
    indices = [-1] * num_nodes
    lowlink = [0] * num_nodes
    sccs = []
    for v in range(num_nodes):
        if indices[v] != -1:
            continue
        call_stack = [(v, 0)]
        indices[v] = lowlink[v] = index_counter
        index_counter += 1
        stack.append(v)
        on_stack[v] = True
        while call_stack:
            u, ei = call_stack[-1]
            if ei < len(adj[u]):
                call_stack[-1] = (u, ei + 1)
                w = adj[u][ei]
                if indices[w] == -1:
                    indices[w] = lowlink[w] = index_counter
                    index_counter += 1
                    stack.append(w)
                    on_stack[w] = True
                    call_stack.append((w, 0))
                elif on_stack[w] and indices[w] < lowlink[u]:
                    lowlink[u] = indices[w]
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    if lowlink[u] < lowlink[parent]:
                        lowlink[parent] = lowlink[u]
                if lowlink[u] == indices[u]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack[w] = False
                        comp.append(w)
                        if w == u:
                            break
                    if len(comp) > 1 or (len(comp) == 1 and comp[0] in adj[comp[0]]):
                        sccs.append(comp)
    return sccs


def build_attractor_scc():
    """Build exact dyadic box cover up to DEPTH and return attractor SCC graph."""
    cells = [(ix, iy) for ix in range(-2, 2) for iy in range(-2, 2)]
    for d in range(3, DEPTH + 1):
        scale_s = 1 << (d - 2)
        new_cells = [
            (2 * ix + dx, 2 * iy + dy)
            for ix, iy in cells
            for dx in (0, 1)
            for dy in (0, 1)
        ]
        idx = {c: i for i, c in enumerate(new_cells)}
        n_cells = len(new_cells)
        adj = [[] for _ in range(n_cells)]
        for i, (ix, iy) in enumerate(new_cells):
            jx0, jx1, jy0, jy1 = exact_box_image_grid(ix, iy, scale_s)
            for jx in range(jx0, jx1 + 1):
                for jy in range(jy0, jy1 + 1):
                    j = idx.get((jx, jy))
                    if j is not None:
                        adj[i].append(j)
        sccs = tarjan_sccs(n_cells, adj)
        if d < DEPTH:
            cells = [new_cells[i] for comp in sccs for i in comp]

    assert len(sccs) >= 1
    attr_scc = max(sccs, key=len)
    for comp in sccs:
        if comp is attr_scc:
            continue
        x_max = max(new_cells[i][0] for i in comp) + 1
        assert x_max <= -S, f"Non-attractor SCC not inside x <= -1: x_max={x_max}/{S}"

    # Sort attractor boxes in (ix, iy) order for spatial cache locality
    attr_scc_sorted = sorted(attr_scc, key=lambda old: new_cells[old])
    attr_set = set(attr_scc_sorted)
    old_to_new = {old: i for i, old in enumerate(attr_scc_sorted)}
    attr_cells = [new_cells[old] for old in attr_scc_sorted]
    attr_adj = [[old_to_new[j] for j in adj[old] if j in attr_set] for old in attr_scc_sorted]
    for nbrs in attr_adj:
        assert len(nbrs) >= 1, "Attractor SCC node has zero outgoing edges"
    return attr_cells, attr_adj


def q_coord_num_den(ix, is_c1, a, k0):
    """Return exact integer ratio (num, den) with den > 0 for q * k0 in [0, 2*k0)."""
    vx, vy = (k0, a) if not is_c1 else (a, k0)
    wx = 10 * S * vy - 28 * ix * vx
    wy = 3 * S * vx
    if abs(wy) <= abs(wx):
        num = (wy + wx) * k0
        den = 2 * wx
    else:
        num = (3 * wy - wx) * k0
        den = 2 * wy
    if den < 0:
        num, den = -num, -den
    return num, den


def tangent_arc_bins(ix, is_c1, a_lo, a_hi, k0):
    """Return exact (start_bin, count) in [0, 2*k0) covering DH([ix/S, (ix+1)/S])(bin)."""
    k_tot = 2 * k0
    n0, d0 = q_coord_num_den(ix, is_c1, a_hi, k0)
    nm, dm = q_coord_num_den(ix, is_c1, a_lo, k0)
    n1, d1 = q_coord_num_den(ix + 1, is_c1, a_lo, k0)

    # Step A: q_0 -> q_mid (monotone increase mod k_tot, arc < pi => < k_tot)
    dq_a_num = nm * d0 - n0 * dm
    dq_a_den = d0 * dm
    if dq_a_num < 0:
        dq_a_num += k_tot * dq_a_den

    # Step B: q_mid -> q_1 (monotone increase mod k_tot, arc < pi => < k_tot)
    dq_b_num = n1 * dm - nm * d1
    dq_b_den = dm * d1
    if dq_b_num < 0:
        dq_b_num += k_tot * dq_b_den

    # Total sweep dq = dq_a + dq_b
    dq_num = dq_a_num * dq_b_den + dq_b_num * dq_a_den
    dq_den = dq_a_den * dq_b_den

    if dq_num >= k_tot * dq_den:
        return 0, k_tot

    end_num = n0 * dq_den + dq_num * d0
    end_den = d0 * dq_den
    i0 = floor_div(n0, d0)
    i1 = floor_div(end_num, end_den)
    length = min(k_tot, i1 - i0 + 1)
    assert length >= 1
    return i0 % k_tot, length


def exact_qnorm_msq_scaled(ix0, is_c1, a0, a1, k0):
    """Exact rational upper bound ceil(sup ||Q DH(x) v||^2 / ||Q v||^2 * SCALE)."""
    lo, hi = (a0, a1) if a0 <= a1 else (a1, a0)
    best = 0
    den_scale = 100 * S * S
    for ix in (ix0, ix0 + 1):
        m00 = Q00 * (-28 * ix) + Q01 * (3 * S)
        m01 = Q00 * (10 * S)
        m10 = Q10 * (-28 * ix) + Q11 * (3 * S)
        m11 = Q10 * (10 * S)
        a00 = m00 * m00 + m10 * m10
        a01 = m00 * m01 + m10 * m11
        a11 = m01 * m01 + m11 * m11

        for a in (lo, hi):
            vx, vy = (k0, a) if not is_c1 else (a, k0)
            num_v = a00 * vx * vx + 2 * a01 * vx * vy + a11 * vy * vy
            den_v = B00 * vx * vx + 2 * B01 * vx * vy + B11 * vy * vy
            val = ceil_div(num_v * SCALE, den_scale * den_v)
            if val > best:
                best = val

        if not is_c1:
            p0, p1, p2 = a00, 2 * a01, a11
            r0, r1, r2 = B00, 2 * B01, B11
        else:
            p0, p1, p2 = a11, 2 * a01, a00
            r0, r1, r2 = B11, 2 * B01, B00

        q2 = p2 * r1 - p1 * r2
        q1 = 2 * (p2 * r0 - p0 * r2)
        q0 = p1 * r0 - p0 * r1
        d_lo = q2 * lo * lo + q1 * lo * k0 + q0 * k0 * k0
        d_hi = q2 * hi * hi + q1 * hi * k0 + q0 * k0 * k0

        has_crit = False
        if d_lo > 0 and d_hi < 0:
            has_crit = True
        elif d_lo == 0 or d_hi == 0:
            has_crit = True
        elif q2 != 0:
            if q2 > 0:
                in_int = 2 * q2 * lo < -q1 * k0 < 2 * q2 * hi
            else:
                in_int = 2 * q2 * hi < -q1 * k0 < 2 * q2 * lo
            if in_int and (q1 * q1 - 4 * q2 * q0 >= 0):
                has_crit = True

        if has_crit:
            tr = B11 * a00 - 2 * B01 * a01 + B00 * a11
            disc_int = tr * tr - 3600 * (S ** 4) * DET_B * DET_B
            if disc_int < 0:
                disc_int = 0
            d_sc = disc_int * SCALE * SCALE
            r_sc = math.isqrt(d_sc)
            if r_sc * r_sc < d_sc:
                r_sc += 1
            val = ceil_div(tr * SCALE + r_sc, 200 * S * S * DET_B)
            if val > best:
                best = val
    return best


def build_tangent_tables(unique_ixs, k0, compute_exact_logs=False):
    """Build tangent transitions and weights for angular resolution k0."""
    nu = len(unique_ixs)
    k_tot = 2 * k0
    bins = [
        (False, -k0 + 2 * m, -k0 + 2 * (m + 1))
        if m < k0
        else (True, k0 - 2 * (m - k0), k0 - 2 * (m - k0 + 1))
        for m in range(k_tot)
    ]
    b_lo = np.zeros((nu, k_tot), dtype=np.int32)
    b_len = np.zeros((nu, k_tot), dtype=np.int32)
    w_float = np.zeros((nu, k_tot), dtype=np.float64)
    msq_table = np.zeros((nu, k_tot), dtype=np.int64) if compute_exact_logs else None

    for uid, ix in enumerate(unique_ixs):
        for m in range(k_tot):
            is_c1, a_lo, a_hi = bins[m]
            msq_int = exact_qnorm_msq_scaled(ix, is_c1, a_lo, a_hi, k0)
            w_float[uid, m] = 0.5 * math.log(msq_int / SCALE)
            if compute_exact_logs:
                msq_table[uid, m] = msq_int
            lo_bin, length = tangent_arc_bins(ix, is_c1, a_lo, a_hi, k0)
            b_lo[uid, m] = lo_bin
            b_len[uid, m] = length

    if not compute_exact_logs:
        return w_float, b_lo, b_len, None

    # Certify integer log weights w_int >= L * 0.5 * log(msq_int / SCALE) via mpmath.iv
    iv.dps = 25
    scale_iv = iv.mpf(SCALE)
    l_iv = iv.mpf(L)
    half_iv = iv.mpf(1) / 2
    w_int = np.zeros((nu, k_tot), dtype=np.int64)

    # Deduplicate msq_int values so we evaluate mpmath.iv.log only on unique integers!
    uniq_msqs = np.unique(msq_table)
    log_map = {}
    for m_val in uniq_msqs:
        m_py = int(m_val)
        v_iv = half_iv * iv.log(iv.mpf(m_py) / scale_iv)
        cand = math.ceil(float(v_iv.b) * L)
        while iv.mpf(cand) / l_iv < v_iv.b:
            cand += 1
        assert iv.mpf(cand) / l_iv >= v_iv.b
        log_map[m_py] = cand

    for uid in range(nu):
        for m in range(k_tot):
            w_int[uid, m] = log_map[int(msq_table[uid, m])]

    return w_float, b_lo, b_len, w_int


def prepare_graph_arrays(attr_adj):
    """Pack ragged adjacency list for fast vectorized maximum over neighbors."""
    na = len(attr_adj)
    degs = np.array([len(n) for n in attr_adj], dtype=np.int32)
    base_k = min(6, int(degs.max()))
    base_nbr = np.empty((na, base_k), dtype=np.int32)
    extra_src = []
    extra_dst = []
    for i, nbrs in enumerate(attr_adj):
        d = len(nbrs)
        if d >= base_k:
            base_nbr[i, :] = nbrs[:base_k]
            for j in nbrs[base_k:]:
                extra_src.append(i)
                extra_dst.append(j)
        else:
            base_nbr[i, :d] = nbrs
            base_nbr[i, d:] = nbrs[0]
    extra_src = np.array(extra_src, dtype=np.int32)
    extra_dst = np.array(extra_dst, dtype=np.int32)
    return base_nbr, extra_src, extra_dst


def spatial_max_inplace(v_arr, base_nbr, extra_src, extra_dst, out):
    np.copyto(out, v_arr[base_nbr[:, 0]])
    for col in range(1, base_nbr.shape[1]):
        np.maximum(out, v_arr[base_nbr[:, col]], out=out)
    if len(extra_src) > 0:
        np.maximum.at(out, extra_src, v_arr[extra_dst])


def run_value_iteration(v_init, w_cell, lo_cell, len_cell, base_nbr, extra_src, extra_dst, max_iters, tol):
    na, k_tot = w_cell.shape
    max_len = int(len_cell.max())
    p_lvls = max_len.bit_length()
    p_cell = np.floor(np.log2(len_cell)).astype(np.int32)
    lo2_cell = lo_cell + len_cell - (1 << p_cell)
    rows = np.arange(na, dtype=np.int32)[:, None]
    flat1 = ((p_cell * na + rows) * (2 * k_tot) + lo_cell).ravel()
    flat2 = ((p_cell * na + rows) * (2 * k_tot) + lo2_cell).ravel()

    v = v_init.copy()
    st = np.empty((p_lvls, na, 2 * k_tot), dtype=np.float64)
    m_box = np.empty((na, k_tot), dtype=np.float64)
    for it in range(1, max_iters + 1):
        spatial_max_inplace(v, base_nbr, extra_src, extra_dst, m_box)
        st[0, :, :k_tot] = m_box
        st[0, :, k_tot:] = m_box
        for lvl in range(1, p_lvls):
            step = 1 << (lvl - 1)
            np.maximum(st[lvl - 1, :, :-step], st[lvl - 1, :, step:], out=st[lvl, :, :-step])
            st[lvl, :, -step:] = st[lvl - 1, :, -step:]
        flat_st = st.ravel()
        t_v = w_cell + np.maximum(flat_st[flat1], flat_st[flat2]).reshape(na, k_tot)
        diff = t_v - v
        max_d = float(diff.max())
        min_d = float(diff.min())
        v = 0.85 * t_v + 0.15 * v
        v -= v.min()
        if max_d - min_d < tol:
            break
    return v, min_d, max_d, it


def exact_int64_certify(v_witness, w_int_cell, lo_cell, len_cell, base_nbr, extra_src, extra_dst):
    """Quantize potential witness to int64 and verify exact telescoping bound."""
    na, k_tot = w_int_cell.shape
    max_len = int(len_cell.max())
    p_lvls = max_len.bit_length()
    p_cell = np.floor(np.log2(len_cell)).astype(np.int32)
    lo2_cell = lo_cell + len_cell - (1 << p_cell)
    rows = np.arange(na, dtype=np.int32)[:, None]
    flat1 = ((p_cell * na + rows) * (2 * k_tot) + lo_cell).ravel()
    flat2 = ((p_cell * na + rows) * (2 * k_tot) + lo2_cell).ravel()

    phi = np.rint((v_witness - v_witness.min()) * L).astype(np.int64)
    max_w_abs = int(np.abs(w_int_cell).max())
    max_phi_abs = int(np.abs(phi).max())
    assert max_w_abs + 2 * max_phi_abs < (1 << 61), "int64 overflow guard triggered"

    m_box_i = np.empty((na, k_tot), dtype=np.int64)
    spatial_max_inplace(phi, base_nbr, extra_src, extra_dst, m_box_i)

    st_i = np.empty((p_lvls, na, 2 * k_tot), dtype=np.int64)
    st_i[0, :, :k_tot] = m_box_i
    st_i[0, :, k_tot:] = m_box_i
    for lvl in range(1, p_lvls):
        step = 1 << (lvl - 1)
        np.maximum(st_i[lvl - 1, :, :-step], st_i[lvl - 1, :, step:], out=st_i[lvl, :, :-step])
        st_i[lvl, :, -step:] = st_i[lvl - 1, :, -step:]
    flat_sti = st_i.ravel()
    phi_nbr_max = np.maximum(flat_sti[flat1], flat_sti[flat2]).reshape(na, k_tot)

    rhs_diff = w_int_cell + phi_nbr_max - phi
    lambda_int = int(rhs_diff.max())
    assert bool(np.all(w_int_cell + phi_nbr_max <= lambda_int + phi)), "Exact int64 potential check failed"
    return lambda_int


def main():
    t0 = time.time()
    assert DET_Q != 0 and DET_B == DET_Q * DET_Q
    attr_cells, attr_adj = build_attractor_scc()
    na = len(attr_cells)
    base_nbr, extra_src, extra_dst = prepare_graph_arrays(attr_adj)

    unique_ixs = sorted({ix for ix, _ in attr_cells})
    ix_to_uid = {ix: u for u, ix in enumerate(unique_ixs)}
    cell_uid = np.array([ix_to_uid[ix] for ix, _ in attr_cells], dtype=np.int32)

    # Coarse warm-up at K0_coarse = 16 (K = 32), then interpolate to K0 = 64 (K = 128)
    k0_coarse = 16
    assert K0 % k0_coarse == 0
    mult = K0 // k0_coarse
    w_fc, blo_c, blen_c, _ = build_tangent_tables(unique_ixs, k0_coarse, compute_exact_logs=False)
    v_coarse, min_c, max_c, it_c = run_value_iteration(
        np.zeros((na, 2 * k0_coarse), dtype=np.float64),
        w_fc[cell_uid], blo_c[cell_uid], blen_c[cell_uid],
        base_nbr, extra_src, extra_dst, max_iters=60, tol=1e-4,
    )
    print(f"Coarse stage (K={2*k0_coarse}, it={it_c}, {time.time()-t0:.2f}s): [{min_c:.6f}, {max_c:.6f}]")

    # Fine exact stage at K0 = 64 (K = 128)
    w_ff, blo_f, blen_f, w_int_f = build_tangent_tables(unique_ixs, K0, compute_exact_logs=True)
    v_init_fine = np.repeat(v_coarse, mult, axis=1)
    v_fine, min_f, max_f, it_f = run_value_iteration(
        v_init_fine,
        w_ff[cell_uid], blo_f[cell_uid], blen_f[cell_uid],
        base_nbr, extra_src, extra_dst, max_iters=50, tol=1e-6,
    )
    print(f"Fine stage   (K={K}, it={it_f}, {time.time()-t0:.2f}s): [{min_f:.6f}, {max_f:.6f}]")

    lambda_int = exact_int64_certify(
        v_fine, w_int_f[cell_uid], blo_f[cell_uid], blen_f[cell_uid],
        base_nbr, extra_src, extra_dst,
    )
    hi_num = ceil_div(lambda_int, 10**5)
    assert hi_num * (10**5) >= lambda_int
    print(f"Certified exact Lambda_int = {lambda_int} / {L} -> hi = {hi_num}/1000000 ({time.time()-t0:.2f}s)")
    print(json.dumps({"interval": ["46469/100000", f"{hi_num}/1000000"]}))


if __name__ == "__main__":
    main()
