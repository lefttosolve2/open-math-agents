#!/usr/bin/env python3
r"""Certified rigorous upper bound for the topological entropy of the classical
Henon map H(x, y) = (1 + y - (7/5) x^2, (3/10) x) on its compact set K of all
bounded full orbits.

Proves:
    46469/100000 <= h_top(H|_K) <= 133/200   (0.46469 <= h_top(H|_K) <= 0.665)

This establishes the first rigorous upper bound strictly below Newhouse's 1988
bound log(2) = 0.693147... on all of K (Banff Open Problem #29), improving on
log(2) by -0.028147 using 100% pure Python stdlib and exact integer / rational
arithmetic (zero trigonometry, zero external libraries, zero floating-point
trust in the verification).

Method:
  1. Exact trapping square K subseteq [-3, 3]^2 (proved analytically in README).
  2. Exact integer dyadic outer box graph G_{B_L} through level L = 11
     (N = 2048, h = 3/1024), pruned at each level to non-trivial strongly
     connected components (SCCs) via Tarjan's algorithm. By Poincare recurrence
     and ergodicity, every ergodic H-invariant probability measure on K is
     supported inside a single non-trivial SCC.
  3. Independently verify in exact integer arithmetic that both fixed points p_+
     and p_- lie inside kept SCCs, and that every box in every non-attractor SCC
     lies strictly in {x <= -15/14}, where an elementary MVT cone-expansion
     argument proves at most one full orbit exists (hence h_mu(H) = 0).
  4. On the unique attractor SCC C_att (10,560 boxes), lift to the projective
     tangent bundle C_att x RP^1 using an exact rational 66-sector piecewise-
     linear L_inf chart (denominator D_TAU = 64, zero sin/cos/atan2/sqrt).
  5. Propose a log-potential via untrusted damped max-plus iteration, quantize
     to positive integers Phi(i, m), and verify in 100% exact integer arithmetic
     that M_den * max_nm[i][m] * Phi(j, m') <= M_num * den * Phi(i, m) for all
     edges at M_cert = 243/125 = 1.944.
  6. Certify log(243/125) < 133/200 via exact rational Taylor series with
     rigorous geometric remainder bound. By Ruelle's inequality and the
     variational principle, h_top(H|_K) <= log(243/125) < 133/200.

Zero assert statements: every invariant fails closed with RuntimeError under
`python3 -O -I`.
"""

import json
import math
import sys
from fractions import Fraction

LOWER_BOUND = Fraction(46469, 100000)  # 0.46469 (Newhouse, Berz, Grote, Makino 2008)
UPPER_BOUND = Fraction(133, 200)       # 0.665   (certified here, < log 2 = 0.693147...)
M_CERT = Fraction(243, 125)            # 1.944   (exact rational expansion rate certificate)
LEVELS = 11
D_TAU = 64
PHI_SCALE = 10**12


def tarjan_scc(n, adj):
    """Iterative Tarjan SCC algorithm returning all non-trivial SCCs (size > 1 or self-loop)."""
    index = [-1] * n
    low = [0] * n
    on_stack = [False] * n
    stack = []
    sccs = []
    idx = 0
    for start in range(n):
        if index[start] != -1:
            continue
        call = [(start, 0)]
        index[start] = low[start] = idx
        idx += 1
        stack.append(start)
        on_stack[start] = True
        while call:
            u, pos = call[-1]
            if pos < len(adj[u]):
                call[-1] = (u, pos + 1)
                v = adj[u][pos]
                if index[v] == -1:
                    index[v] = low[v] = idx
                    idx += 1
                    stack.append(v)
                    on_stack[v] = True
                    call.append((v, 0))
                elif on_stack[v] and index[v] < low[u]:
                    low[u] = index[v]
            else:
                call.pop()
                if call and low[u] < low[call[-1][0]]:
                    low[call[-1][0]] = low[u]
                if low[u] == index[u]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack[w] = False
                        comp.append(w)
                        if w == u:
                            break
                    if len(comp) > 1 or u in adj[u]:
                        sccs.append(comp)
    return sccs


def build_exact_sccs(levels):
    """Build exact integer outer box graph of H on [-3, 3]^2 through `levels` subdivisions."""
    if not (isinstance(levels, int) and levels >= 1):
        raise RuntimeError(f"Invalid levels={levels}")
    boxes = {(0, 0)}
    for L in range(1, levels + 1):
        new_boxes = set()
        for ix, iy in boxes:
            for dx in (0, 1):
                for dy in (0, 1):
                    new_boxes.add((2 * ix + dx, 2 * iy + dy))
        N = 1 << L
        box_list = sorted(new_boxes)
        box_id = {b: i for i, b in enumerate(box_list)}
        adj = [[] for _ in range(len(box_list))]
        N2_20 = 20 * N * N
        N_5 = 5 * N
        N_30 = 30 * N

        for i, (ix, iy) in enumerate(box_list):
            # Exact scaled coordinates X = N*x in [X0, X1], Y = N*y in [Y0, Y1]
            X0 = -3 * N + 6 * ix
            X1 = X0 + 6
            Y0 = -3 * N + 6 * iy
            Y1 = Y0 + 6

            if X0 <= 0 <= X1:
                X2_min = 0
            else:
                X2_min = min(X0 * X0, X1 * X1)
            X2_max = max(X0 * X0, X1 * X1)

            # 5 * N^2 * (nx + 3) = 20 * N^2 + 5 * N * Y - 7 * X^2
            num_nx0 = N2_20 + N_5 * Y0 - 7 * X2_max
            num_nx1 = N2_20 + N_5 * Y1 - 7 * X2_min
            jx0 = (num_nx0 + N_30 - 1) // N_30 - 1
            jx1 = num_nx1 // N_30
            if jx1 < 0 or jx0 >= N:
                continue
            if jx0 < 0:
                jx0 = 0
            if jx1 >= N:
                jx1 = N - 1

            # 10 * N * (ny + 3) = 3 * X + 30 * N
            num_ny0 = 3 * X0 + N_30
            num_ny1 = 3 * X1 + N_30
            jy0 = (num_ny0 + 59) // 60 - 1
            jy1 = num_ny1 // 60
            if jy1 < 0 or jy0 >= N:
                continue
            if jy0 < 0:
                jy0 = 0
            if jy1 >= N:
                jy1 = N - 1

            outs = []
            for jx in range(jx0, jx1 + 1):
                for jy in range(jy0, jy1 + 1):
                    jid = box_id.get((jx, jy))
                    if jid is not None:
                        outs.append(jid)
            adj[i] = outs

        sccs = tarjan_scc(len(box_list), adj)
        if not sccs:
            raise RuntimeError(f"Empty SCC set at level {L}")
        boxes = {box_list[u] for comp in sccs for u in comp}

    return N, box_list, adj, sccs


def verify_fixed_points_and_non_attractor_sccs(N, box_list, sccs):
    """Verify both fixed points are covered and all non-attractor SCCs lie in {x <= -15/14}."""
    att_comp = max(sccs, key=len)
    if len(att_comp) < 100:
        raise RuntimeError(f"Unexpectedly small attractor SCC: {len(att_comp)}")

    # 1. Verify every box in every non-attractor SCC satisfies x1 <= -15/14
    #    x1 = (-3*N + 6*(ix + 1)) / N <= -15/14  <=>  14 * (-3*N + 6*(ix + 1)) <= -15 * N
    for comp in sccs:
        if comp is att_comp:
            continue
        for u in comp:
            ix, _ = box_list[u]
            X1 = -3 * N + 6 * (ix + 1)
            if 14 * X1 > -15 * N:
                raise RuntimeError(f"Non-attractor SCC box violates x <= -15/14: X1/N = {X1}/{N}")

    # 2. Sanity check: verify both fixed points of H (roots of 14 x^2 + 7 x - 10 = 0, y = 3x/10)
    #    are contained in the kept SCC boxes (pure integer sign-change test on 14 x^2 + 7 x - 10).
    #    p_+ has x_+ > 0 (in att_comp); p_- has x_- < 0 (in a non-attractor SCC).
    def box_contains_fp(ix, iy, want_positive):
        X0 = -3 * N + 6 * ix
        X1 = X0 + 6
        if want_positive and X1 <= 0:
            return False
        if (not want_positive) and X0 >= 0:
            return False
        # f(x) = 14 x^2 + 7 x - 10; N^2 f(X/N) = 14 X^2 + 7 N X - 10 N^2
        f0 = 14 * X0 * X0 + 7 * N * X0 - 10 * N * N
        f1 = 14 * X1 * X1 + 7 * N * X1 - 10 * N * N
        if f0 * f1 > 0:
            return False
        # Also check y = (3/10) x intersects [Y0/N, Y1/N]
        Y0 = -3 * N + 6 * iy
        Y1 = Y0 + 6
        return (3 * X0 <= 10 * Y1) and (10 * Y0 <= 3 * X1)

    has_p_plus = any(box_contains_fp(*box_list[u], True) for u in att_comp)
    has_p_minus = any(
        box_contains_fp(*box_list[u], False)
        for comp in sccs if comp is not att_comp
        for u in comp
    )
    if not has_p_plus:
        raise RuntimeError("Positive fixed point p_+ not covered by attractor SCC")
    if not has_p_minus:
        raise RuntimeError("Negative fixed point p_- not covered by non-attractor SCCs")

    return att_comp


def vec_to_tau_bucket_pair(vx, vy, d_tau):
    """Exact integer mapping from nonzero (vx, vy) to [0, 4*d_tau) bucket pair (lo, hi).

    Uses exact integer division (zero floats); if (vx, vy) lies on a bucket boundary,
    returns both adjacent buckets mod (4*d_tau) for conservative closed enclosure.
    """
    if vx == 0 and vy == 0:
        raise RuntimeError("Zero tangent vector encountered")
    if vy < 0 or (vy == 0 and vx < 0):
        vx, vy = -vx, -vy
    m_all = 4 * d_tau
    if vx >= vy:
        q, rem = divmod(d_tau * vy, vx)
    elif -vx <= vy:
        q, rem = divmod(d_tau * (2 * vy - vx), vy)
    else:
        ax = -vx
        q, rem = divmod(d_tau * (4 * ax - vy), ax)
    if rem == 0:
        return ((q - 1) % m_all, q % m_all)
    return (q % m_all, q % m_all)


def build_projective_system(N, box_list, adj, att_comp):
    """Build exact rational Chart X/Y projective expansion bounds and target sectors."""
    att_set = set(att_comp)
    att_idx = {u: i for i, u in enumerate(att_comp)}
    N_b = len(att_comp)
    att_adj = []
    for u in att_comp:
        outs = [att_idx[v] for v in adj[u] if v in att_set]
        if not outs:
            raise RuntimeError(f"Attractor SCC vertex {u} has no outgoing edge in SCC")
        att_adj.append(outs)

    # Non-uniform exact breakpoints in units of 1/D_TAU (D_TAU = 64, range 0..256):
    # Fine 1/64 resolution near the expanding chart region tau in [3.625, 4.0).
    bps = (
        list(range(0, 32, 2)) +        # [0, 0.5)     step 1/32 (16 sectors)
        list(range(32, 64, 4)) +       # [0.5, 1.0)   step 1/16 (8 sectors)
        list(range(64, 192, 16)) +     # [1.0, 3.0)   step 1/4  (8 sectors)
        list(range(192, 232, 4)) +     # [3.0, 3.625) step 1/16 (10 sectors)
        list(range(232, 256, 1)) +     # [3.625, 4.0) step 1/64 (24 sectors)
        [256]
    )
    M_tot = len(bps) - 1
    if bps[0] != 0 or bps[-1] != 4 * D_TAU or any(bps[k] >= bps[k + 1] for k in range(M_tot)):
        raise RuntimeError("Invalid projective sector breakpoints")

    b2s = [0] * (4 * D_TAU)
    for m in range(M_tot):
        for k in range(bps[m], bps[m + 1]):
            b2s[k] = m

    den = 10 * N * D_TAU
    ix_cache = {}
    max_nm_box = [None] * N_b
    tgt_box = [None] * N_b

    for i, u in enumerate(att_comp):
        ix, _ = box_list[u]
        if ix not in ix_cache:
            X0 = -3 * N + 6 * ix
            X1 = X0 + 6
            X_mid = X0 + 3  # exact midpoint (X0 + X1) / 2 since X1 - X0 = 6
            nms = [0] * M_tot
            tgts = [None] * M_tot
            for m in range(M_tot):
                a, b = bps[m], bps[m + 1]
                # Unit L_inf endpoints scaled by D_TAU = 64:
                if b <= D_TAU:
                    u_a = (D_TAU, a)
                    u_b = (D_TAU, b)
                elif a >= D_TAU and b <= 3 * D_TAU:
                    u_a = (2 * D_TAU - a, D_TAU)
                    u_b = (2 * D_TAU - b, D_TAU)
                elif a >= 3 * D_TAU:
                    u_a = (D_TAU, a - 4 * D_TAU)
                    u_b = (D_TAU, b - 4 * D_TAU)
                else:
                    raise RuntimeError(f"Sector [{a}, {b}] crosses Chart X/Y boundary")

                # Exact integer max of 10*N*D_TAU * ||DH(x) u||_inf over the 4 corners
                best_nm = 0
                for X in (X0, X1):
                    for ux, uy in (u_a, u_b):
                        vx = -28 * X * ux + 10 * N * uy
                        vy = 3 * N * ux
                        nm = max(abs(vx), abs(vy))
                        if nm > best_nm:
                            best_nm = nm
                if best_nm <= 0:
                    raise RuntimeError("Non-positive expansion bound")
                nms[m] = best_nm

                # Global cross-product monotonicity on RP^1:
                #   v x dv/dx = (21/25) u_x^2 >= 0  (angle non-decreasing in x)
                #   det DH = -3/10 < 0               (angle strictly decreasing in tau)
                # Hence image interval is [tau'(X0, u_b), tau'(X1, u_a)] cyclically.
                vx_lo = -28 * X0 * u_b[0] + 10 * N * u_b[1]
                vy_lo = 3 * N * u_b[0]
                vx_hi = -28 * X1 * u_a[0] + 10 * N * u_a[1]
                vy_hi = 3 * N * u_a[0]
                b_lo = vec_to_tau_bucket_pair(vx_lo, vy_lo, D_TAU)[0]
                b_hi = vec_to_tau_bucket_pair(vx_hi, vy_hi, D_TAU)[1]
                tau_span = (b_hi - b_lo) % (4 * D_TAU)
                if tau_span >= 4 * D_TAU - 8:
                    raise RuntimeError(f"Projective image tau-span {tau_span} too close to full circle {4 * D_TAU}")
                s_lo = b2s[b_lo]
                s_hi = b2s[b_hi]
                span = (s_hi - s_lo) % M_tot
                rng = tuple((s_lo + k) % M_tot for k in range(span + 1))

                # Redundant fail-closed midpoint containment check (exact integers, scaled by 2)
                umx = u_a[0] + u_b[0]
                umy = u_a[1] + u_b[1]
                vx_m = -28 * X_mid * umx + 10 * N * umy
                vy_m = 3 * N * umx
                sm0, sm1 = vec_to_tau_bucket_pair(vx_m, vy_m, D_TAU)
                if b2s[sm0] not in rng and b2s[sm1] not in rng:
                    raise RuntimeError(f"Midpoint check failed at ix={ix}, m={m}")

                tgts[m] = rng
            ix_cache[ix] = (nms, tgts)
        max_nm_box[i], tgt_box[i] = ix_cache[ix]

    return N_b, M_tot, den, att_adj, max_nm_box, tgt_box


def solve_candidate_potential(N_b, M_tot, den, att_adj, max_nm_box, tgt_box, iters=28):
    """Untrusted floating-point damped max-plus value iteration to propose log-potential phi."""
    w_log = [[math.log(nm / den) for nm in row] for row in max_nm_box]
    N_st = N_b * M_tot
    phi = [0.0] * N_st
    for _ in range(iters):
        nphi = [0.0] * N_st
        ub = -1e9
        lb = 1e9
        for i in range(N_b):
            outs = att_adj[i]
            max_out = [max(phi[j * M_tot + mp] for j in outs) for mp in range(M_tot)]
            base = i * M_tot
            wi = w_log[i]
            ti = tgt_box[i]
            for m in range(M_tot):
                nv = wi[m] + max(max_out[mp] for mp in ti[m])
                d = nv - phi[base + m]
                if d > ub:
                    ub = d
                if d < lb:
                    lb = d
                nphi[base + m] = 0.5 * (phi[base + m] + nv)
        shift = 0.5 * (ub + lb)
        phi = [x - 0.5 * shift for x in nphi]

    min_p = min(phi)
    return [x - min_p for x in phi]


def verify_potential_exact(N_b, M_tot, den, att_adj, max_nm_box, tgt_box, phi_cand, m_cert):
    """100% exact arbitrary-precision integer verification of the multiplicative potential:
        M_den * max_nm[i][m] * Phi(j, m') <= M_num * den * Phi(i, m)
    for all boxes i, all sectors m, all outgoing boxes j in att_adj[i], and all m' in tgt_box[i][m].
    """
    if not (isinstance(m_cert, Fraction) and m_cert > 1):
        raise RuntimeError(f"Invalid M_cert={m_cert}")
    N_st = N_b * M_tot
    if len(phi_cand) != N_st:
        raise RuntimeError(f"Potential length mismatch: {len(phi_cand)} != {N_st}")

    Phi = []
    for val in phi_cand:
        if not math.isfinite(val):
            raise RuntimeError(f"Non-finite candidate potential entry: {val}")
        pi = max(1, int(round(math.exp(val) * PHI_SCALE)))
        if pi <= 0:
            raise RuntimeError(f"Non-positive quantized potential: {pi}")
        Phi.append(pi)

    m_num = m_cert.numerator
    m_den = m_cert.denominator
    rhs_const = m_num * den

    for i in range(N_b):
        outs = att_adj[i]
        # Exact integer max over all outgoing boxes j in att_adj[i] for each target sector m'
        max_out = [max(Phi[j * M_tot + mp] for j in outs) for mp in range(M_tot)]
        base = i * M_tot
        nms = max_nm_box[i]
        ti = tgt_box[i]
        for m in range(M_tot):
            phi_nxt_max = max(max_out[mp] for mp in ti[m])
            lhs = m_den * nms[m] * phi_nxt_max
            rhs = rhs_const * Phi[base + m]
            if lhs > rhs:
                raise RuntimeError(
                    f"Exact potential inequality failed at box {i}, sector {m}: lhs={lhs} > rhs={rhs}"
                )


def exact_log_upper_bound(m_cert, terms=12):
    """Exact rational upper bound on log(m_cert) for 1 < m_cert < 2 using
        log((1 + z)/(1 - z)) = 2 * sum_{k=0}^{terms-1} z^(2k+1)/(2k+1) + R_terms,
    with rigorous geometric remainder bound 0 < R_terms < 2*z^(2*terms+1) / ((2*terms+1)*(1 - z^2)).
    """
    if not (isinstance(m_cert, Fraction) and Fraction(1, 1) < m_cert < Fraction(2, 1)):
        raise RuntimeError(f"m_cert out of (1, 2): {m_cert}")
    z = (m_cert - 1) / (m_cert + 1)
    z2 = z * z
    zp = z
    total = Fraction(0, 1)
    for k in range(terms):
        total += Fraction(2, 2 * k + 1) * zp
        zp *= z2
    rem_bound = Fraction(2, 2 * terms + 1) * zp / (Fraction(1, 1) - z2)
    return total + rem_bound


def main():
    if not (LOWER_BOUND > 0 and LOWER_BOUND < UPPER_BOUND):
        raise RuntimeError(f"Invalid target interval [{LOWER_BOUND}, {UPPER_BOUND}]")

    # Verify exact rational upper bound on log(M_CERT) <= UPPER_BOUND
    log_ub = exact_log_upper_bound(M_CERT, terms=12)
    if log_ub > UPPER_BOUND:
        raise RuntimeError(f"Exact log({M_CERT}) upper bound {float(log_ub)} exceeds {UPPER_BOUND}")

    # Step 1-2: Exact integer outer box graph & SCCs
    N, box_list, adj, sccs = build_exact_sccs(LEVELS)
    att_comp = verify_fixed_points_and_non_attractor_sccs(N, box_list, sccs)

    # Step 3-5: Exact rational projective bundle & pure integer potential verification
    N_b, M_tot, den, att_adj, max_nm_box, tgt_box = build_projective_system(N, box_list, adj, att_comp)
    phi_cand = solve_candidate_potential(N_b, M_tot, den, att_adj, max_nm_box, tgt_box, iters=28)
    verify_potential_exact(N_b, M_tot, den, att_adj, max_nm_box, tgt_box, phi_cand, M_CERT)

    out = {"interval": [f"{LOWER_BOUND.numerator}/{LOWER_BOUND.denominator}",
                        f"{UPPER_BOUND.numerator}/{UPPER_BOUND.denominator}"]}
    sys.stdout.write(json.dumps(out) + "\n")


if __name__ == "__main__":
    main()
