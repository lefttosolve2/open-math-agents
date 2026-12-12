"""Exact 3x3x3 full-union block comparison for nearest-neighbour site percolation on Z^3."""

import itertools
import json
import sys
import time
from fractions import Fraction
from math import comb

import numpy as np

SITES = list(itertools.product(range(3), repeat=3))
FACES = [
    [i for i, pt in enumerate(SITES) if pt[axis] == side]
    for axis in range(3)
    for side in (0, 2)
]
CUBE = (1 << 27) - 1
FACE = (1 << 9) - 1
FACE_BITS = [sum(1 << i for i in face) for face in FACES]
POP9 = np.array([bin(i).count("1") for i in range(512)], dtype=np.uint8)

RATE_BITS = 18
RATE_UNIT = 1 << RATE_BITS
MASS_UNIT = 1 << 45  # Safe for signed int64 Mobius sums: 243 * 8 * 2^45 < 2^56 << 2^63

# Three score threshold buckets: bucket b means sum_{f=1}^5 W(T_f) >= THRESHOLDS[b].
THRESHOLDS = (32, 36, 40)
NB = len(THRESHOLDS)
MIN_BUCKET = {
    2: (1,),
    1: (2, 3, 5, 7, 11, 13, 325, 327, 335, 365, 367, 495),
}

# Bootstrap chain from Campanino-Russo (1985) p_c < 1/2 down to the certified upper bound.
CHAIN = tuple(map(Fraction, (
    "0.5", "0.465", "0.445", "0.436", "0.4325", "0.432",
)))

# Published lower bound: Georgakopoulos & Panagiotis (2023) + Barequet & Shalah (2022).
LOWER = Fraction("12613/50000")


def pop27(x):
    return (
        POP9[x & 511].astype(np.uint8)
        + POP9[(x >> 9) & 511].astype(np.uint8)
        + POP9[(x >> 18) & 511].astype(np.uint8)
    )


def permute_bits(mask, permutation):
    return sum(((mask >> i) & 1) << j for i, j in enumerate(permutation))


def square_symmetries():
    """D4 action on the 9-bit entry face and on the 5-bit exit-face vector."""
    entries = list(itertools.product(range(3), repeat=2))
    exits = [(1, 1), (0, 1), (2, 1), (1, 0), (1, 2)]
    group = []
    for swap, flip_y, flip_z in itertools.product(range(2), repeat=3):
        def transform(point):
            y, z = reversed(point) if swap else point
            return (2 - y if flip_y else y, 2 - z if flip_z else z)

        tables = []
        for points in (entries, exits):
            perm = [points.index(transform(pt)) for pt in points]
            tables.append(
                np.array([permute_bits(m, perm) for m in range(1 << len(points))], dtype=np.int32)
            )
        group.append(tuple(tables))
    return group


def plane_pairs(group):
    """First two x-planes modulo D4, with each orbit's multiplicity."""
    action = np.array([face for face, _ in group])
    pairs = []
    for first in range(512):
        if action[:, first].min() != first:
            continue
        stab = action[action[:, first] == first]
        for second in np.flatnonzero(stab.min(axis=0) == np.arange(512)):
            fixed = np.count_nonzero(stab[:, second] == second)
            pairs.append((first | (int(second) << 9), 8 // fixed))
    assert sum(w for _, w in pairs) == 512 * 512
    return np.array(pairs, dtype=np.uint32)


def face_trace(comp, face):
    out = np.zeros(len(comp), dtype=np.uint16)
    for j, i in enumerate(face):
        out |= ((comp >> i) & 1).astype(np.uint16) << j
    return out


def make_face_weights(least):
    """Fixed D4-invariant integer face weight W[mask] in 0..20."""
    W = np.zeros(512, dtype=np.int32)
    for m in range(1, 512):
        c = bin(m).count("1")
        val = 1.0 - (1.0 - 0.32) ** c
        if (m >> 4) & 1:
            val += 0.04
        edges = ((m >> 1) & 1) + ((m >> 3) & 1) + ((m >> 5) & 1) + ((m >> 7) & 1)
        val += 0.015 * edges
        W[m] = int(round(min(1.0, val) * 20))
    return W[least]


def precompute_mobius_patterns():
    """For k in 1..5 and nonempty J subset {0..k-1}, Mobius inversion terms I subset J."""
    pats = {}
    for k in range(1, 6):
        k_list = []
        for J in range(1, 1 << k):
            j_bits = [j for j in range(k) if (J >> j) & 1]
            sub = []
            I = J
            while True:
                sign = 1 if (bin(J ^ I).count("1") % 2 == 0) else -1
                not_I = ((1 << k) - 1) ^ I
                sub.append((not_I, sign))
                if I == 0:
                    break
                I = (I - 1) & J
            k_list.append((J, j_bits, sub))
        pats[k] = k_list
    return pats


def superset_sos(table):
    """In-place superset sum over axis 1 (9-bit mask): T[:, U] = sum_{M superset U} T[:, M]."""
    nb = table.shape[0]
    for bit in range(9):
        step = 1 << bit
        view = table.reshape(nb, -1, 2, step, *table.shape[2:])
        view[:, :, 0] += view[:, :, 1]
    return table


def extract_entry_components(configs):
    """Extract all connected components intersecting x=0 (at most 5 per 3x3x3 cube)."""
    rem = configs.copy()
    comps = []
    while np.any(rem & FACE):
        m0 = (rem & FACE).astype(np.int64)
        seed = (m0 & -m0).astype(np.uint32)
        c = seed.copy()
        while True:
            g = c.copy()
            for ax, sh in enumerate((9, 3, 1)):
                g |= (c & (CUBE ^ FACE_BITS[2 * ax + 1])) << sh
                g |= (c & (CUBE ^ FACE_BITS[2 * ax])) >> sh
            g &= rem
            if np.array_equal(g, c):
                break
            c = g
        rem ^= c
        em = (c & FACE).astype(np.uint16)
        exs = [face_trace(c, f) for f in FACES[1:]]
        comps.append((em, exs))
    return comps


def increasing_events():
    """Generate all 7,579 nontrivial increasing events in {0, 1}^5."""
    events = [0, 1]
    for dim in range(5):
        events = [
            lo | (hi << (1 << dim))
            for lo in events
            for hi in events
            if (lo & hi) == lo
        ]
    events = [e for e in events if e not in (0, (1 << 32) - 1)]
    assert len(set(events)) == 7579
    return np.array([[(e >> x) & 1 for x in range(32)] for e in events], dtype=np.int64)


def build_exact_census(pairs, W, score_to_b, mobius_pats, group):
    """Exact 2^27 Mobius-SOS census of full-union C(omega, U) across all score buckets."""
    last = np.arange(512, dtype=np.uint32) << 18
    census = np.zeros((NB, 512, 28), dtype=np.int64)
    totals = np.zeros(28, dtype=np.int64)
    min_t = THRESHOLDS[0]

    for start in range(0, len(pairs), 128):
        lower_planes, weights = pairs[start : start + 128].T
        configs = (lower_planes[:, None] | last).ravel()
        orbit = np.repeat(weights, 512).astype(np.int64)
        occupied = pop27(configs).astype(np.int32)
        np.add.at(totals, occupied, orbit)

        comps = extract_entry_components(configs)
        k_arr = np.zeros(len(configs), dtype=np.int32)
        for em, _ in comps:
            k_arr += (em != 0).astype(np.int32)

        for k in range(1, len(comps) + 1):
            idx = np.flatnonzero(k_arr == k)
            if len(idx) == 0:
                continue
            occ_k = occupied[idx]
            orb_k = orbit[idx]
            ems = [comps[j][0][idx].astype(np.int32) for j in range(k)]
            exss = [[comps[j][1][f][idx].astype(np.int32) for f in range(5)] for j in range(k)]
            union_E = [np.zeros(len(idx), dtype=np.int32)] * (1 << k)
            for S in range(1, 1 << k):
                lsb = S & -S
                j = lsb.bit_length() - 1
                union_E[S] = union_E[S ^ lsb] | ems[j]

            for _, j_bits, sub in mobius_pats[k]:
                sc = np.zeros(len(idx), dtype=np.int32)
                for f in range(5):
                    ef = exss[j_bits[0]][f].copy()
                    for j in j_bits[1:]:
                        ef |= exss[j][f]
                    sc += W[ef]
                keep = sc >= min_t
                if not np.any(keep):
                    continue
                b = score_to_b[sc[keep]]
                ok_occ = occ_k[keep]
                ok_orb = orb_k[keep]
                for not_I, sign in sub:
                    bar_A = FACE ^ union_E[not_I][keep]
                    np.add.at(census, (b, bar_A, ok_occ), sign * ok_orb)

    assert totals.tolist() == [comb(27, k) for k in range(28)]
    superset_sos(census)
    expanded = sum(census[:, face, :] for face, _ in group)
    assert np.all(expanded >= 0) and np.all(expanded % 8 == 0)
    return (expanded // 8)[::-1].cumsum(axis=0)[::-1]


def verify_all_links(pairs, W, score_to_b, mobius_pats, group, census_suf, bucket, representatives, events):
    """Verify every link (q, p) in CHAIN in a single exact 2^27 streaming pass."""
    links = list(zip(CHAIN, CHAIN[1:]))
    n_links = len(links)
    link_meta = []
    for q_f, p_f in links:
        den = p_f.denominator ** 27
        weights = [p_f.numerator**k * (p_f.denominator - p_f.numerator) ** (27 - k) for k in range(28)]
        hits_all = census_suf @ np.asarray(weights, dtype=object)
        hit = np.array([int(hits_all[bucket[u], u]) for u in range(512)], dtype=object)
        assert hit[0] == 0 and all(h > 0 for h in hit[1:])
        assert hit[FACE] * q_f.denominator >= q_f.numerator * den
        rates = np.array([int(h) * RATE_UNIT // den for h in hit], dtype=np.int64)
        mass = np.array([[m * w * MASS_UNIT // den for m in range(9)] for w in weights], dtype=np.int64)
        assert int(mass.max()) * RATE_UNIT + RATE_UNIT < 2**63
        link_meta.append((q_f, p_f, den, hit, rates, mass))

    hists = [np.zeros((NB * 512, 32), dtype=np.int64) for _ in range(n_links)]
    last = np.arange(512, dtype=np.uint32) << 18
    min_t = THRESHOLDS[0]

    for start in range(0, len(pairs), 128):
        lower_planes, weights = pairs[start : start + 128].T
        configs = (lower_planes[:, None] | last).ravel()
        orbit = np.repeat(weights, 512).astype(np.int64)
        occupied = pop27(configs).astype(np.int32)

        comps = extract_entry_components(configs)
        k_arr = np.zeros(len(configs), dtype=np.int32)
        for em, _ in comps:
            k_arr += (em != 0).astype(np.int32)

        for k in range(1, len(comps) + 1):
            idx = np.flatnonzero(k_arr == k)
            if len(idx) == 0:
                continue
            occ_k = occupied[idx]
            orb_k = orbit[idx]
            ems = [comps[j][0][idx].astype(np.int32) for j in range(k)]
            exss = [[comps[j][1][f][idx].astype(np.int32) for f in range(5)] for j in range(k)]
            union_E = [np.zeros(len(idx), dtype=np.int32)] * (1 << k)
            for S in range(1, 1 << k):
                lsb = S & -S
                j = lsb.bit_length() - 1
                union_E[S] = union_E[S ^ lsb] | ems[j]

            for _, j_bits, sub in mobius_pats[k]:
                efs = []
                sc = np.zeros(len(idx), dtype=np.int32)
                for f in range(5):
                    ef = exss[j_bits[0]][f].copy()
                    for j in j_bits[1:]:
                        ef |= exss[j][f]
                    efs.append(ef)
                    sc += W[ef]
                keep = sc >= min_t
                if not np.any(keep):
                    continue
                b = score_to_b[sc[keep]]
                ok_occ = occ_k[keep]
                ok_orb = orb_k[keep]
                efs_k = [ef[keep] for ef in efs]
                mob_orders = []
                for not_I, sign in sub:
                    key = b * 512 + (FACE if not_I == 0 else (FACE ^ union_E[not_I][keep]))
                    order = key.argsort()
                    ks = key[order]
                    starts = np.flatnonzero(np.r_[True, ks[1:] != ks[:-1]])
                    mob_orders.append((order, ks[starts], starts, sign))

                for li in range(n_links):
                    _, _, _, _, rates, mass = link_meta[li]
                    w0 = mass[ok_occ, ok_orb]
                    ch = [rates[ef] for ef in efs_k]
                    cur = [w0]
                    for f in range(4, -1, -1):
                        cf = ch[f]
                        nxt = []
                        for arr in cur:
                            prod = arr * cf
                            nxt.append(arr - ((prod + RATE_UNIT - 1) >> RATE_BITS))
                            nxt.append(prod >> RATE_BITS)
                        cur = nxt
                    atoms = np.stack(cur, axis=1)
                    hf = hists[li]
                    for order, uniq_k, starts, sign in mob_orders:
                        s = np.add.reduceat(atoms[order], starts, axis=0)
                        if sign == 1:
                            hf[uniq_k] += s
                        else:
                            hf[uniq_k] -= s

    for li, (q_f, p_f, den, hit, _, _) in enumerate(link_meta):
        h3 = hists[li].reshape(NB, 512, 32)
        superset_sos(h3)
        joint = sum(h3[:, a, :][:, :, b_perm] for a, b_perm in group)
        joint_suf = joint[::-1].cumsum(axis=0)[::-1]
        pw = np.asarray(
            [q_f.numerator ** x.bit_count() * (q_f.denominator - q_f.numerator) ** (5 - x.bit_count()) for x in range(32)],
            dtype=object,
        )
        targets = events @ pw
        q_den = q_f.denominator ** 5
        margin = None
        for u in representatives:
            atom_masses = joint_suf[bucket[u], u]
            assert np.all(atom_masses >= 0)
            tot_m = int(atom_masses.sum())
            assert 0 <= tot_m <= 8 * MASS_UNIT
            assert tot_m * den <= 8 * MASS_UNIT * int(hit[u])
            left = (events @ atom_masses).astype(object) * (den * q_den)
            common = 8 * MASS_UNIT * int(hit[u])
            diff = int((left - targets * common).min())
            if diff < 0:
                raise ValueError(
                    f"Domination failed at p={p_f}, q={q_f}, mask={u}, margin={float(Fraction(diff, common * q_den)):+.6f}"
                )
            sl = Fraction(diff, common * q_den)
            margin = sl if margin is None else min(margin, sl)
        print(
            f"p={p_f}, q={q_f}, min conditional margin >= {int(margin * 10**6)}/1000000",
            file=sys.stderr,
            flush=True,
        )


def main():
    t0 = time.time()
    # Published lower bound check: Georgakopoulos & Panagiotis (2023) + Barequet & Shalah (2022)
    a, b = LOWER.as_integer_ratio()
    assert b**b * 2000**a > a**a * (b - a) ** (b - a) * 18767**a

    group = square_symmetries()
    least = np.min([face for face, _ in group], axis=0)
    representatives = np.unique(least[1:])
    assert len(representatives) == 101

    bucket = np.zeros(512, dtype=np.intp)
    for b_idx, masks in MIN_BUCKET.items():
        bucket[np.isin(least, masks)] = b_idx

    W = make_face_weights(least)
    score_to_b = np.full(105, -1, dtype=np.int32)
    for s in range(105):
        for b_idx in range(NB - 1, -1, -1):
            if s >= THRESHOLDS[b_idx]:
                score_to_b[s] = b_idx
                break

    mobius_pats = precompute_mobius_patterns()
    pairs = plane_pairs(group)
    events = increasing_events()

    census_suf = build_exact_census(pairs, W, score_to_b, mobius_pats, group)
    verify_all_links(pairs, W, score_to_b, mobius_pats, group, census_suf, bucket, representatives, events)
    print(f"Verified in {time.time() - t0:.1f}s", file=sys.stderr, flush=True)
    print(json.dumps({"interval": [str(LOWER), str(CHAIN[-1])]}))


if __name__ == "__main__":
    main()
