#!/usr/bin/env python3
"""Exact rational certificate for a homogeneous mono-monostatic convex polyhedron.

This self-contained script reconstructs an explicit convex polyhedron P
from exact integer half-spaces A_f*x + B_f*y + C_f*z <= D_f and certifies in 100% exact
Python integer and rational (fractions.Fraction) arithmetic (zero floating-point values
trusted anywhere) that:
  1. All F half-spaces have nonzero, pairwise-distinct outward normal directions.
  2. All V vertices are exact reduced rationals solved via exact integer Cramer's rule
     from their defining plane triples, and are pairwise distinct.
  3. Every face cycle lies exactly on its defining plane and forms a simple, strictly
     convex, CCW-oriented planar polygon.
  4. The faces glue along twin half-edges into a closed, connected, orientable
     2-manifold with Euler characteristic V - E + F = 2 and single cyclic vertex fans.
  5. Global strict convexity: every vertex k not on face f strictly satisfies
     A_f*x_k + B_f*y_k + C_f*z_k < D_f (verified exhaustively across all F*V pairs using
     a pure-integer bounding-box hierarchy with exact leaf verification).
  6. Exact uniform-density volume V > 0 and exact rational centroid G are computed via
     balanced tree summation of exact rational tetrahedra, and G lies strictly inside P.
  7. Exact nondegeneracy holds for every face, edge, and vertex, and the equilibrium
     counts satisfy (S, H, U) = (1, 0, 1) (with direct all-vertex verification of
     <v* - G, w - v*> < 0 for the unique unstable vertex v* and every w != v*).
"""
import json
import math
import sys
import time
from fractions import Fraction


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def det3(a, b, c):
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def tree_sum(items):
    """Balanced binary tree sum of Fractions."""
    if not items:
        return Fraction(0)
    cur = list(items)
    while len(cur) > 1:
        nxt = []
        n = len(cur)
        for i in range(0, n - 1, 2):
            nxt.append(cur[i] + cur[i + 1])
        if n & 1:
            nxt.append(cur[-1])
        cur = nxt
    return cur[0]


def solve_vertex_exact(p1, p2, p3):
    """Solve n_i . v = d_i in exact reduced integer form (px, py, pz, q) with q > 0."""
    a1, b1, c1, d1 = p1
    a2, b2, c2, d2 = p2
    a3, b3, c3, d3 = p3
    m1 = b2 * c3 - b3 * c2
    m2 = a2 * c3 - a3 * c2
    m3 = a2 * b3 - a3 * b2
    q = a1 * m1 - b1 * m2 + c1 * m3
    if q == 0:
        raise ValueError("Singular plane triple for vertex")
    px = d1 * m1 - b1 * (d2 * c3 - d3 * c2) + c1 * (d2 * b3 - d3 * b2)
    py = a1 * (d2 * c3 - d3 * c2) - d1 * m2 + c1 * (a2 * d3 - a3 * d2)
    pz = a1 * (b2 * d3 - b3 * d2) - b1 * (a2 * d3 - a3 * d2) + d1 * m3
    if q < 0:
        px, py, pz, q = -px, -py, -pz, -q
    g = math.gcd(math.gcd(abs(px), abs(py)), math.gcd(abs(pz), q))
    if g > 1:
        px //= g
        py //= g
        pz //= g
        q //= g
    return (px, py, pz, q)


def build_bvh(vboxes, idxs, leaf_size=16):
    """Pure-integer exact bounding-box hierarchy over vertices."""
    xlo = min(vboxes[i][0] for i in idxs)
    xhi = max(vboxes[i][1] for i in idxs)
    ylo = min(vboxes[i][2] for i in idxs)
    yhi = max(vboxes[i][3] for i in idxs)
    zlo = min(vboxes[i][4] for i in idxs)
    zhi = max(vboxes[i][5] for i in idxs)
    if len(idxs) <= leaf_size:
        return (xlo, xhi, ylo, yhi, zlo, zhi, idxs, None, None)
    sx, sy, sz = xhi - xlo, yhi - ylo, zhi - zlo
    axis = 0 if (sx >= sy and sx >= sz) else (2 if sy >= sz else 4)
    idxs.sort(key=lambda i: vboxes[i][axis])
    mid = len(idxs) // 2
    left = build_bvh(vboxes, idxs[:mid], leaf_size)
    right = build_bvh(vboxes, idxs[mid:], leaf_size)
    return (xlo, xhi, ylo, yhi, zlo, zhi, None, left, right)


def verify_polyhedron_exact(planes, vtriples, faces, require_101=True):
    """Certify convexity, exact face count, centroid, nondegeneracy, and (S,H,U)."""
    t0 = time.monotonic()
    F = len(planes)
    V = len(vtriples)
    assert len(faces) == F, f"Face count mismatch: {len(faces)} != {F}"
    assert F >= 4 and V >= 4

    # 1. Distinct primitive outward normal directions
    seen_dirs = set()
    for fi, (A, B, C, D) in enumerate(planes):
        assert A != 0 or B != 0 or C != 0, f"Zero normal on plane {fi}"
        g = math.gcd(math.gcd(abs(A), abs(B)), abs(C))
        d = (A // g, B // g, C // g)
        assert d not in seen_dirs, f"Duplicate outward normal on plane {fi}"
        seen_dirs.add(d)

    # 2. Exact rational vertices from defining triples
    verts = []
    seen_verts = set()
    for vi, (f1, f2, f3) in enumerate(vtriples):
        v = solve_vertex_exact(planes[f1], planes[f2], planes[f3])
        assert v not in seen_verts, f"Duplicate vertex {vi}"
        seen_verts.add(v)
        verts.append(v)

    # 3 & 4. Coplanarity, simple strict planar CCW convexity, and closed 2-sphere topology
    half_edge_to_face = {}
    adj = [set() for _ in range(V)]
    v_out_edges = [{} for _ in range(V)]
    face_sets = []

    for fi, cyc in enumerate(faces):
        m = len(cyc)
        assert m >= 3, f"Face {fi} has < 3 vertices"
        fset = set(cyc)
        assert len(fset) == m, f"Face {fi} repeats a vertex"
        face_sets.append(fset)
        A, B, C, D = planes[fi]
        nf = (A, B, C)
        for vi in cyc:
            px, py, pz, q = verts[vi]
            assert A * px + B * py + C * pz == D * q, f"Vertex {vi} not on plane {fi}"
        for i in range(m):
            ia = cyc[i]
            ib = cyc[(i + 1) % m]
            iprev = cyc[(i - 1) % m]
            assert (ia, ib) not in half_edge_to_face, f"Duplicate half-edge ({ia},{ib})"
            half_edge_to_face[(ia, ib)] = fi
            adj[ia].add(ib)
            adj[ib].add(ia)
            assert ib not in v_out_edges[ia], f"Non-manifold fan at vertex {ia}"
            v_out_edges[ia][ib] = iprev

            pax, pay, paz, qa = verts[ia]
            pbx, pby, pbz, qb = verts[ib]
            ex = qa * pbx - qb * pax
            ey = qa * pby - qb * pay
            ez = qa * pbz - qb * paz
            tx, ty, tz = cross(nf, (ex, ey, ez))
            assert tx != 0 or ty != 0 or tz != 0, f"Degenerate edge ({ia},{ib})"
            for j in range(m):
                ic = cyc[j]
                if ic == ia or ic == ib:
                    continue
                pcx, pcy, pcz, qc = verts[ic]
                wx = qa * pcx - qc * pax
                wy = qa * pcy - qc * pay
                wz = qa * pcz - qc * paz
                assert tx * wx + ty * wy + tz * wz > 0, (
                    f"Face {fi} not strictly convex CCW at edge ({ia},{ib}) vs {ic}"
                )

    undirected_edges = []
    for (ia, ib), f1 in half_edge_to_face.items():
        assert (ib, ia) in half_edge_to_face, f"Open boundary edge ({ia},{ib})"
        f2 = half_edge_to_face[(ib, ia)]
        assert f1 != f2, f"Folded edge ({ia},{ib})"
        if ia < ib:
            undirected_edges.append((ia, ib, f1, f2))
    E = len(undirected_edges)
    assert V - E + F == 2, f"Euler check failed: V={V}, E={E}, F={F}"

    for vi in range(V):
        deg = len(adj[vi])
        assert deg >= 3, f"Vertex {vi} has degree {deg} < 3"
        start = next(iter(v_out_edges[vi]))
        cur = start
        steps = 0
        while True:
            cur = v_out_edges[vi][cur]
            steps += 1
            if cur == start or steps > deg:
                break
        assert cur == start and steps == deg, f"Non-manifold vertex {vi}"

    visited = [False] * V
    stack = [0]
    visited[0] = True
    n_vis = 1
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if not visited[w]:
                visited[w] = True
                n_vis += 1
                stack.append(w)
    assert n_vis == V, f"Disconnected 1-skeleton ({n_vis}/{V})"

    # 5. Exhaustive global strict convexity (exact integer BVH + exact leaf check)
    M = 1 << 32
    vboxes = []
    for px, py, pz, q in verts:
        xlo = (M * px) // q
        ylo = (M * py) // q
        zlo = (M * pz) // q
        vboxes.append((xlo, xlo + 1, ylo, ylo + 1, zlo, zlo + 1))
    bvh = build_bvh(vboxes, list(range(V)), leaf_size=16)

    for fi, (A, B, C, D) in enumerate(planes):
        MD = M * D
        fset = face_sets[fi]
        nodes = [bvh]
        while nodes:
            xlo, xhi, ylo, yhi, zlo, zhi, leaf, left, right = nodes.pop()
            ub = (
                A * (xhi if A >= 0 else xlo)
                + B * (yhi if B >= 0 else ylo)
                + C * (zhi if C >= 0 else zlo)
            )
            if ub < MD:
                continue
            if leaf is not None:
                for k in leaf:
                    if k in fset:
                        continue
                    px, py, pz, q = verts[k]
                    assert A * px + B * py + C * pz < D * q, (
                        f"Convexity violated: plane {fi} vs vertex {k}"
                    )
            else:
                nodes.append(left)
                nodes.append(right)

    # 6. Exact uniform-density volume and exact rational centroid G
    w_terms, mx_terms, my_terms, mz_terms = [], [], [], []
    for cyc in faces:
        v0 = verts[cyc[0]]
        p0 = (v0[0], v0[1], v0[2])
        q0 = v0[3]
        for i in range(1, len(cyc) - 1):
            v1 = verts[cyc[i]]
            v2 = verts[cyc[i + 1]]
            p1 = (v1[0], v1[1], v1[2])
            p2 = (v2[0], v2[1], v2[2])
            q1, q2 = v1[3], v2[3]
            num_w = det3(p0, p1, p2)
            den_w = q0 * q1 * q2
            w_terms.append(Fraction(num_w, den_w))
            q12, q02, q01 = q1 * q2, q0 * q2, q0 * q1
            den2 = den_w * den_w
            mx_terms.append(Fraction(num_w * (p0[0] * q12 + p1[0] * q02 + p2[0] * q01), den2))
            my_terms.append(Fraction(num_w * (p0[1] * q12 + p1[1] * q02 + p2[1] * q01), den2))
            mz_terms.append(Fraction(num_w * (p0[2] * q12 + p1[2] * q02 + p2[2] * q01), den2))

    V6 = tree_sum(w_terms)
    assert V6 > 0, f"Non-positive volume: V6={V6}"
    V24 = 4 * V6
    Gx = tree_sum(mx_terms) / V24
    Gy = tree_sum(my_terms) / V24
    Gz = tree_sum(mz_terms) / V24

    # Exact 128-bit integer brackets around exact rational G (exact Fraction fallback if needed)
    K = 1 << 128

    def bracket(fr):
        nk = fr.numerator * K
        lo = nk // fr.denominator
        hi = lo if (nk % fr.denominator == 0) else lo + 1
        return lo, hi

    gx_lo, gx_hi = bracket(Gx)
    gy_lo, gy_hi = bracket(Gy)
    gz_lo, gz_hi = bracket(Gz)

    def sign_lin_G(cx, cy, cz, c0):
        c0K = c0 * K
        lo = (
            cx * (gx_lo if cx >= 0 else gx_hi)
            + cy * (gy_lo if cy >= 0 else gy_hi)
            + cz * (gz_lo if cz >= 0 else gz_hi)
            + c0K
        )
        if lo > 0:
            return 1
        hi = (
            cx * (gx_hi if cx >= 0 else gx_lo)
            + cy * (gy_hi if cy >= 0 else gy_lo)
            + cz * (gz_hi if cz >= 0 else gz_lo)
            + c0K
        )
        if hi < 0:
            return -1
        val = cx * Gx + cy * Gy + cz * Gz + c0
        return 1 if val > 0 else (-1 if val < 0 else 0)

    # Confirm centroid G lies strictly inside P
    for fi, (A, B, C, D) in enumerate(planes):
        assert sign_lin_G(A, B, C, -D) < 0, f"Centroid not strictly inside plane {fi}"

    # 7a. Faces: stability and strict nondegeneracy
    edge_face_sign = {}
    stable_faces = []
    for fi, cyc in enumerate(faces):
        nf = planes[fi][:3]
        all_pos = True
        m = len(cyc)
        for i in range(m):
            ia, ib = cyc[i], cyc[(i + 1) % m]
            pax, pay, paz, qa = verts[ia]
            pbx, pby, pbz, qb = verts[ib]
            ex, ey, ez = qa * pbx - qb * pax, qa * pby - qb * pay, qa * pbz - qb * paz
            tx, ty, tz = cross(nf, (ex, ey, ez))
            s = sign_lin_G(qa * tx, qa * ty, qa * tz, -(tx * pax + ty * pay + tz * paz))
            assert s != 0, f"Degenerate face {fi} edge ({ia},{ib})"
            edge_face_sign[(fi, ia, ib)] = s
            if s < 0:
                all_pos = False
        if all_pos:
            stable_faces.append(fi)

    # 7b. Edges: saddles and strict nondegeneracy
    saddle_edges = []
    for ia, ib, f1, f2 in undirected_edges:
        pax, pay, paz, qa = verts[ia]
        pbx, pby, pbz, qb = verts[ib]
        ex, ey, ez = qa * pbx - qb * pax, qa * pby - qb * pay, qa * pbz - qb * paz
        pa_s = sign_lin_G(qa * ex, qa * ey, qa * ez, -(ex * pax + ey * pay + ez * paz))
        pb_s = sign_lin_G(-qb * ex, -qb * ey, -qb * ez, ex * pbx + ey * pby + ez * pbz)
        assert pa_s != 0 and pb_s != 0, f"Degenerate edge ({ia},{ib})"
        if pa_s > 0 and pb_s > 0:
            s1 = edge_face_sign[(f1, ia, ib)]
            s2 = edge_face_sign[(f2, ib, ia)]
            assert s1 != 0 and s2 != 0
            if s1 > 0 and s2 > 0:
                saddle_edges.append((ia, ib))

    # 7c. Vertices: instability and strict nondegeneracy
    unstable_verts = []
    for vi in range(V):
        pvx, pvy, pvz, qv = verts[vi]
        max_s = -2
        for wi in adj[vi]:
            pwx, pwy, pwz, qw = verts[wi]
            dx, dy, dz = qv * pwx - qw * pvx, qv * pwy - qw * pvy, qv * pwz - qw * pvz
            s = sign_lin_G(-qv * dx, -qv * dy, -qv * dz, dx * pvx + dy * pvy + dz * pvz)
            if s > max_s:
                max_s = s
        assert max_s != 0, f"Degenerate vertex {vi}: v - G on normal-cone boundary"
        if max_s < 0:
            unstable_verts.append(vi)

    # Direct verification of <v* - G, w - v*> < 0 against ALL other vertices w != v*
    for vi in unstable_verts:
        pvx, pvy, pvz, qv = verts[vi]
        for wi in range(V):
            if wi == vi:
                continue
            pwx, pwy, pwz, qw = verts[wi]
            dx, dy, dz = qv * pwx - qw * pvx, qv * pwy - qw * pvy, qv * pwz - qw * pvz
            assert sign_lin_G(-qv * dx, -qv * dy, -qv * dz, dx * pvx + dy * pvy + dz * pvz) < 0

    S, H, U = len(stable_faces), len(saddle_edges), len(unstable_verts)
    assert S - H + U == 2, f"Poincare-Hopf failed: ({S},{H},{U})"
    if require_101:
        assert S == 1 and H == 0 and U == 1, f"Not mono-monostatic: ({S},{H},{U})"

    return {
        "F": F, "E": E, "V": V, "S": S, "H": H, "U": U,
        "V6": V6, "G": (Gx, Gy, Gz),
        "stable_faces": stable_faces, "unstable_verts": unstable_verts,
        "elapsed_s": time.monotonic() - t0,
    }


def expand_orbits(sym_mode, orbits):
    planes = []
    for mult, A, B, C, D in orbits:
        if mult == 1:
            planes.append((A, B, C, D))
        elif sym_mode == 1:
            planes.append((A, B, C, D))
            planes.append((A, -B, C, D))
        elif sym_mode == 0:
            if mult == 2:
                if B == 0:
                    planes.extend([(A, 0, C, D), (-A, 0, C, D)])
                else:
                    planes.extend([(0, B, C, D), (0, -B, C, D)])
            else:
                planes.extend([
                    (A, B, C, D), (-A, B, C, D),
                    (A, -B, C, D), (-A, -B, C, D),
                ])
    return planes


def load_embedded():
    planes = expand_orbits(SYM_MODE, ORBITS)
    vtriples = [tuple(map(int, row.split(","))) for row in VTRIPLES_RAW.split(";") if row]
    faces = [list(map(int, row.split(","))) for row in FACES_RAW.split(";") if row]
    return planes, vtriples, faces


def fmt_frac_dec(fr, digits=10):
    """Format an exact Fraction to fixed decimal places using pure integer arithmetic."""
    neg = fr < 0
    n, d = abs(fr.numerator), fr.denominator
    scale = 10 ** digits
    scaled = (n * scale) // d
    whole, frac = divmod(scaled, scale)
    return f"{'-' if neg else ''}{whole}.{frac:0{digits}d}"


def main():
    planes, vtriples, faces = load_embedded()
    res = verify_polyhedron_exact(planes, vtriples, faces, require_101=True)
    Gx, Gy, Gz = res["G"]
    print(
        f"Certified homogeneous mono-monostatic convex polyhedron: "
        f"F={res['F']}, E={res['E']}, V={res['V']}, "
        f"(S,H,U)=({res['S']},{res['H']},{res['U']}), "
        f"G=({fmt_frac_dec(Gx, 10)}, {fmt_frac_dec(Gy, 10)}, {fmt_frac_dec(Gz, 10)}), "
        f"Vol={fmt_frac_dec(res['V6'] / 6, 8)}, "
        f"elapsed={res['elapsed_s']:.2f}s",
        file=sys.stderr,
    )
    print(json.dumps({"interval": ["6", str(res["F"])]}))


SYM_MODE = 2
ORBITS = [
    (1,-111139,-58909,-483919,402959), (1,219017,-226502,388238,575216), (1,-265050,312091,286962,444725),
    (1,471202,163648,-34473,559179), (1,-305195,327452,222780,444348), (1,104089,-359926,331088,500669),
    (1,-135105,393114,-277863,423367), (1,297717,-180071,359081,580647), (1,333889,-7019,-372114,556496),
    (1,427239,1906,-259736,569408), (1,-130784,359514,-321940,422043), (1,-128532,340097,-343240,421330),
    (1,-126225,318746,-363962,420571), (1,-123829,295232,-384063,419753), (1,-121530,-166717,-455451,408204),
    (1,372293,93497,-320400,570937), (1,376528,16556,-328561,561311), (1,452771,-118622,-175862,574420),
    (1,363696,253781,230912,463141), (1,383071,-225106,229311,555835), (1,430946,-131011,-217076,572460),
    (1,-37277,9471,-162168,136410), (1,-116919,-120868,-470872,406262), (1,195417,398944,-229469,545183),
    (1,404627,11442,-293507,566145), (1,252352,257495,346431,451143), (1,200793,290913,353627,447672),
    (1,207332,-397141,222019,443798), (1,351979,352461,43385,518418), (1,447010,-7479,-223888,572717),
    (1,437809,134561,-200541,571292), (1,-121741,269278,-403322,418864), (1,-219859,294417,339088,450099),
    (1,314423,256669,291992,457404), (1,351908,20265,354613,580375), (1,436628,-10776,243392,584431),
    (1,258680,166211,394282,514514), (1,236318,669,440628,579451), (1,-132984,377145,-300128,422720),
    (1,457401,110517,-169028,572740), (1,462722,-8634,-189246,574901), (1,392067,-27142,309106,587297),
    (1,-252600,358279,240477,440747), (1,263622,-376013,197782,447580), (1,162019,-316672,351381,533746),
    (1,328885,-231731,296876,557252), (1,395837,-154440,263556,579240), (1,-137477,407438,-255137,423991),
    (1,-139707,420267,-232073,424594), (1,-191509,416515,199599,436843), (1,-222767,389489,220619,438743),
    (1,491375,-17559,-90786,580830), (1,483613,-13728,-126215,578989), (1,486667,63120,-95766,576480),
    (1,494867,60725,-37671,571993), (1,471545,123338,-111504,567792), (1,474161,-8752,-158413,577142),
    (1,497363,-19886,-47276,581679), (1,-89308,438634,222765,435133), (1,397504,248579,-173779,557219),
    (1,354554,340611,-90973,538043), (1,414774,173077,-219105,566367), (1,336142,311291,-200266,555439),
    (1,476195,-89507,123396,583154), (1,398188,227131,199644,487326), (1,463910,-1632,186508,582983),
    (1,408704,-237228,163351,545797), (1,424095,-250566,85793,530585), (1,465035,147532,109436,541303),
    (1,-295491,-376151,145587,437189), (1,-145157,476814,-39720,429003), (1,-142940,478889,-15279,429531),
    (1,-139926,479935,9092,430057), (1,-138263,479317,33743,430590), (1,-143625,441721,-185080,425750),
    (1,-146564,473709,-64178,428473), (1,-146392,457991,-137164,426860), (1,-147089,464336,-112946,427403),
    (1,-147186,469559,-88603,427940), (1,78025,232377,-49123,263419), (1,-141771,431673,-208709,425179),
    (1,-145198,450473,-161220,426310), (1,335289,-363723,-72710,531151), (1,-166792,-452271,-132783,420487),
    (1,181709,410527,220112,465260), (1,-115976,173569,-454338,415527), (1,-119662,240638,-421633,417883),
    (1,-113001,86602,-479303,412081), (1,-114438,133502,-468061,414023), (1,-117627,208868,-438792,416780),
    (1,86598,356436,339786,441835), (1,53419,367901,334358,440710), (1,-66633,417914,266286,436386),
    (1,-77795,429004,244752,435758), (1,150735,276275,388524,446715), (1,147900,314655,359330,444617),
    (1,119763,342390,344131,443011), (1,477312,124414,81819,550769), (1,495037,-13368,68992,583034),
    (1,495549,66486,-3277,571597), (1,490861,87376,37697,565348), (1,-101195,446767,200396,434509),
    (1,-158709,-473550,-23710,423150), (1,-162429,-470113,-51098,422486), (1,-165076,-465399,-78444,421822),
    (1,-166546,-459446,-105695,421156), (1,-146620,-341409,-334578,414722), (1,-141262,-319615,-357619,413855),
    (1,-126050,-205121,-438220,409684), (1,-130294,-238592,-419639,410914), (1,-134295,-268386,-399918,411989),
    (1,-138064,-295213,-379193,412960), (1,-154435,-391779,269553,435518), (1,-200244,-390280,239966,432909),
    (1,-250539,-385282,196945,433022), (1,-81634,997,493290,592211), (1,-19491,24020,499042,584738),
    (1,-181415,-157904,438355,595168), (1,307236,180268,-350869,566913), (1,217956,313563,-322759,553786),
    (1,342987,257538,-256972,562385), (1,186623,97305,-134921,284068), (1,328701,85055,-367044,563096),
    (1,230506,214291,-388518,554016), (1,-2460,-435985,244767,432883), (1,153880,-408078,244526,440689),
    (1,49452,-427846,253973,435376), (1,-27292,-401612,296585,436819), (1,-31647,-447637,220499,431507),
    (1,102171,-413935,261187,438042), (1,475044,-155588,11223,566029), (1,459256,-185271,-68979,563863),
    (1,465692,-143267,-112275,568068), (1,488156,-72184,-80583,578835), (1,484020,-124408,-15715,572231),
    (1,-82967,-221915,-79814,209906), (1,-164096,-434067,-186169,419130), (1,-161492,-422881,-212348,418437),
    (1,-158329,-410163,-238114,417730), (1,-154371,-395990,-263366,417008), (1,-153737,-379297,-287226,416293),
    (1,-151221,-361236,-310871,415542), (1,-128380,465174,130888,432725), (1,-113418,453389,177693,433886),
    (1,-125642,458615,154553,433261), (1,-133644,474659,82693,431656), (1,-136116,477572,58290,431123),
    (1,-131016,470537,106909,432190), (1,-158943,439477,177756,435026), (1,236643,6815,-440402,540533),
    (1,342770,-126570,-341305,570486), (1,-21962,348819,357552,440806), (1,-13205,382717,321487,438565),
    (1,-167060,287483,373422,447226), (1,-31081,124803,106000,146654), (1,-30835,309924,391147,443233),
    (1,-55621,405476,287220,437017), (1,-40846,264672,422232,446027), (1,20121,376517,328375,439626),
    (1,-130854,336936,345473,443147), (1,-34397,394885,304767,437787), (1,-160584,-451992,141125,427839),
    (1,-142009,-471507,86688,425840), (1,-68460,-233585,57020,213262), (1,-27978,-154575,55692,142987),
    (1,-183379,-433896,167651,429181), (1,-146718,-474317,59141,425160), (1,-110662,-466838,140768,427735),
    (1,-205325,-412748,193600,430573), (1,-151096,-475580,31517,424486), (1,-155166,-475298,3892,423817),
    (1,-57445,-457406,193598,430215), (1,314194,-280789,-269146,559939), (1,196309,-338455,-311306,558980),
    (1,331310,-340519,-155821,539225), (1,234164,-211288,-387975,556375), (1,397206,-169131,-252234,564518),
    (1,20906,-27409,-17058,42293), (1,296990,-178092,-360666,563199), (1,222581,-287358,-343341,559719),
    (1,372313,-247154,-224271,556036), (1,141275,-465677,-114830,527791), (1,59948,23251,495848,581432),
    (1,130863,-71630,477225,593802), (1,146452,53663,475050,562060), (1,153180,232941,415059,449054),
    (1,18781,158672,473783,524150), (1,18284,-221965,447658,575912),
]
VTRIPLES_RAW = (
    "0,4,69;0,4,21;0,21,149;0,22,149;0,22,69;1,27,125;1,27,37;1,37,185;1,125,185;2,4,42;2,4,69;2,69,114;2,32,114;2,"
    "32,153;2,153,159;2,42,159;3,28,60;3,28,64;3,64,68;3,68,97;3,54,97;3,54,55;3,55,59;3,59,60;4,42,50;4,50,73;4,72"
    ",73;4,71,72;4,70,71;4,70,75;4,75,78;4,77,78;4,76,77;4,76,81;4,74,81;4,74,80;4,48,80;4,47,48;4,6,47;4,6,38;4,10"
    ",38;4,10,11;4,11,12;4,12,13;4,13,31;4,31,86;4,86,89;4,85,89;4,85,88;4,87,88;4,21,87;5,127,183;5,127,129;5,129,"
    "185;5,184,185;5,183,184;6,23,47;6,23,38;7,36,43;7,36,185;7,37,185;7,37,43;8,122,149;8,16,122;8,16,176;8,150,17"
    "6;8,150,178;8,149,178;9,29,39;9,20,29;9,20,176;9,24,176;9,24,30;9,30,39;10,11,23;10,23,38;11,12,119;11,23,119;"
    "12,13,119;13,31,119;14,108,175;14,69,108;14,22,69;14,22,175;15,16,61;15,16,122;15,121,122;15,61,121;16,24,61;1"
    "6,24,176;17,20,132;17,20,29;17,29,40;17,40,132;18,28,64;18,28,84;18,33,84;18,33,46;18,19,46;18,19,35;18,35,66;"
    "18,64,66;19,35,66;19,43,46;19,43,66;20,132,176;21,87,149;22,149,175;23,47,79;23,60,79;23,60,62;23,62,119;24,30"
    ",61;25,34,45;25,33,34;25,26,33;25,26,185;25,36,185;25,36,45;26,33,84;26,84,96;26,95,96;26,94,95;26,94,185;27,3"
    "7,43;27,125,171;27,164,171;27,164,169;27,169,170;27,102,170;27,102,181;27,43,181;28,60,79;28,79,84;29,39,40;30"
    ",55,61;30,39,55;31,86,123;31,119,123;32,113,114;32,113,153;33,34,45;33,43,45;33,41,43;33,41,46;36,43,45;39,40,"
    "55;40,55,56;40,56,132;41,43,46;42,50,159;43,66,67;43,82,181;43,67,82;44,129,185;44,125,129;44,125,185;47,48,79"
    ";48,79,80;49,50,73;49,50,154;49,93,154;49,58,93;49,58,148;49,145,148;49,145,146;49,73,146;50,154,159;51,52,133"
    ";51,52,54;51,54,133;52,132,133;52,56,132;52,53,56;52,53,54;53,54,55;53,55,56;54,97,100;54,99,100;54,99,134;54,"
    "57,134;54,57,133;55,59,61;57,133,134;58,84,93;58,84,101;58,101,148;59,61,121;59,120,121;59,62,120;59,60,62;62,"
    "119,120;63,64,68;63,64,67;63,67,68;64,65,66;64,65,67;65,66,67;67,98,130;67,97,98;67,68,97;67,82,131;67,130,131"
    ";69,108,109;69,109,110;69,110,111;69,106,111;69,106,141;69,140,141;69,138,140;69,137,138;69,136,137;69,135,136"
    ";69,83,135;69,83,105;69,104,105;69,103,104;69,102,103;69,102,170;69,169,170;69,166,169;69,165,166;69,114,165;7"
    "0,75,79;70,71,79;71,72,79;72,73,84;72,79,84;73,84,146;74,79,81;74,79,80;75,78,79;76,77,79;76,79,81;77,78,79;82"
    ",131,174;82,174,181;83,105,181;83,135,181;84,145,146;84,145,147;84,101,147;84,91,93;84,90,91;84,90,96;85,88,12"
    "3;85,89,123;86,89,123;87,88,149;88,123,149;90,91,155;90,94,155;90,94,96;91,93,158;91,151,158;91,151,155;92,93,"
    "158;92,93,154;92,154,156;92,156,160;92,158,160;94,95,96;94,155,157;94,157,185;97,98,130;97,100,130;99,100,134;"
    "100,130,134;101,143,147;101,143,148;102,103,181;103,104,181;104,105,181;106,141,177;106,107,111;106,107,177;10"
    "7,111,173;107,173,177;108,109,175;109,110,179;109,175,179;110,111,179;111,173,179;112,115,127;112,115,157;112,"
    "117,157;112,117,153;112,113,153;112,113,165;112,164,165;112,164,171;112,128,171;112,127,128;113,114,168;113,16"
    "5,168;114,165,168;115,127,157;116,157,186;116,127,157;116,127,186;117,153,157;118,120,123;118,120,121;118,121,"
    "122;118,122,123;119,120,123;122,123,149;124,126,128;124,126,127;124,127,128;125,126,129;125,126,171;126,127,12"
    "9;126,128,171;127,183,184;127,184,185;127,185,187;127,186,187;130,131,134;131,174,180;131,132,180;131,132,134;"
    "132,133,134;132,176,180;135,136,181;136,137,181;137,138,181;138,139,140;138,139,181;139,140,177;139,177,181;14"
    "0,141,177;142,144,148;142,143,144;142,143,147;142,147,148;143,144,148;145,147,148;149,175,178;150,176,178;151,"
    "152,158;151,152,160;151,154,160;151,154,159;151,155,159;152,158,160;153,157,159;154,156,160;155,157,159;157,18"
    "5,186;161,162,166;161,162,163;161,163,167;161,164,167;161,164,165;161,165,166;162,163,167;162,166,167;164,166,"
    "167;164,166,169;172,174,180;172,174,177;172,177,179;172,175,179;172,175,178;172,178,180;173,177,179;174,177,18"
    "1;176,178,180;182,185,187;182,185,186;182,186,187"
)
FACES_RAW = (
    "0,1,2,3,4;5,6,7,8;9,10,11,12,13,14,15;16,17,18,19,20,21,22,23;1,0,10,9,24,25,26,27,28,29,30,31,32,33,34,35,36,"
    "37,38,39,40,41,42,43,44,45,46,47,48,49,50;51,52,53,54,55;56,57,39,38;58,59,60,61;62,63,64,65,66,67;68,69,70,71"
    ",72,73;74,41,40,75;76,42,41,74,77;78,43,42,76;44,43,78,79;80,81,82,83;84,85,86,87;64,63,85,84,88,89;90,91,92,9"
    "3;94,95,96,97,98,99,100,101;102,99,98,103,104;70,69,91,90,105;2,1,50,106;83,82,4,3,107;77,74,75,57,56,108,109,"
    "110,111;72,71,89,88,112;113,114,115,116,117,118;116,115,119,120,121,122,123;124,6,5,125,126,127,128,129,130,13"
    "1;17,16,132,133,95,94;92,91,69,68,134;73,72,112,135,136;137,45,44,79,138;13,12,139,140;97,96,119,115,114,141,1"
    "42,143,144;141,114,113;100,99,102;59,58,145,118,117;7,6,124,61,60;57,75,40,39;146,134,68,73,136;134,146,147,14"
    "8,93,92;144,143,149;24,9,15,150;151,104,103,149,143,142,145,58,61,124,131,152,153;154,155,156;142,141,113,118,"
    "145;98,97,144,149,103;108,56,38,37,157;157,37,36,158;159,160,161,162,163,164,165,166;160,159,25,24,150,167;168"
    ",169,170;169,168,171,172,173,174;175,174,173,176;169,174,175,21,20,177,178,179,180,181,170;136,135,182,22,21,1"
    "75,176,147,146;147,176,173,172,148;181,180,183;163,162,184,185,186;23,22,182,187,188,189,190;16,23,190,110,109"
    ",132;182,135,112,88,84,87,187;190,189,191,111,110;192,193,194;193,192,18,17,94,101,195,196;196,195,197;197,195"
    ",101,100,102,104,151;198,199,200,194,193,196,197,151,153,201,202;19,18,192,194,200;11,10,0,4,82,81,203,204,205"
    ",206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222;223,29,28,224;224,28,27,225;225,27,26,226"
    ",227;226,26,25,159,166,228;35,34,229,230;231,30,29,223;33,32,232,233;232,32,31,234;234,31,30,231;133,132,109,1"
    "08,157,158,230,229,233,232,234,231,223,224,225,227;230,158,36,35;233,229,34,33;235,201,153,152,236;237,214,213"
    ",238;119,96,95,133,227,226,228,239,240,241,185,184,242,243,244,120;245,48,47,246;247,46,45,137;106,50,49,248;2"
    "48,49,48,245,249;246,47,46,247;244,243,250,251,252;243,242,253,254,255,250;256,257,258,259,260;253,242,184,162"
    ",161,257,256;123,122,261,252,251,262,263;122,121,261;121,120,244,252,261;20,19,200,199,264,265,177;264,199,198"
    ";179,178,266;178,177,265,267,266;185,241,268,269,186;130,129,218,217,270;270,217,216,271;271,216,215,272;272,2"
    "15,214,237;273,207,206,274,275;275,274,276,277;278,203,81,80;279,204,203,278,280;281,205,204,279;276,274,206,2"
    "05,281,282;283,284,285,286,287,288,289,290,291,292;288,287,140,139,293,294;293,139,12,11,222,295;284,283,296;2"
    "97,298,299;300,286,285;301,302,303,304;111,191,305,138,79,78,76,77;189,188,302,301,305,191;188,187,87,86,303,3"
    "02;303,86,85,63,62,306,304;305,301,304,306,249,245,246,247,137,138;307,308,309;5,8,156,155,310,311,125;311,310"
    ",312,308,307,313;52,51,314,315,316,317,299,298,296,283,292,309,308,312;313,307,309,292,291;155,154,53,52,312,3"
    "10;267,265,264,198,202,318;318,202,201,235,319,320,321;93,148,172,171,322,321,320,323,105,90;168,170,181,183,3"
    "22,171;183,180,179,266,267,318,321,322;238,213,212,324;324,212,211,325;325,211,210,326;326,210,209,327,328;328"
    ",327,329,330;329,327,209,208,331;331,208,207,273;332,333,334,335;334,333,336,269,268;333,332,336;240,239,165,1"
    "64,337;239,228,166,165;334,268,241,240,337,335;163,186,269,336,332,335,337,164;306,62,67,338,107,3,2,106,248,2"
    "49;66,65,339;255,254,340,341,342,343,344;341,340,345;14,13,140,287,286,300,346;343,342,347,258,257,161,160,167"
    ";262,251,250,255,344,348;259,258,347;298,297,349,263,262,348,346,300,285,284,296;253,256,260,345,340,254;346,3"
    "48,344,343,167,150,15,14;345,260,259,347,342,341;350,351,352,353,354,355;356,351,350,357;352,351,356;127,126,2"
    "90,289,354,353,358,359;354,289,288,294,295,222,221,355;359,358,357,350,355,221,220;357,358,353,352,356;294,293"
    ",295;128,127,359,220,219;129,128,219,218;126,125,311,313,291,290;360,361,362,363,364,365;366,277,276,282;319,2"
    "35,236,367,361,360;364,363,280,278,80,83,107,338;89,71,70,105,323,368,339,65,64;362,361,367,330,329,331,273,27"
    "5,277,366;66,339,368,365,364,338,67;363,362,366,282,281,279,280;323,320,319,360,365,368;330,367,236,152,131,13"
    "0,270,271,272,237,238,324,325,326,328;369,370,371;314,51,55;315,314,55,54;154,156,8,7,60,59,117,116,123,263,34"
    "9,370,369,316,315,54,53;371,370,349,297,299,317;316,369,371,317"
)

if __name__ == "__main__":
    main()
