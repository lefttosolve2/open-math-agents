#!/usr/bin/env python3
"""Certified enclosure of E8*, the global minimum of the eight-atom Lennard-Jones energy.

Run:  python3 -I run.py      (Python 3.12, NumPy; one core; about 3 minutes, 0.5 GB)
The last line of standard output is {"interval": ["lo", "hi"]}: exact decimals with
lo < E8* < hi and hi - lo = 10^-75. Progress goes to standard error. README.md has the
mathematics; this docstring says what the program does.

1. UNPACK. SOURCES (at the end of this file) holds the exact checker, twelve Python files
   copied without change from the proof package. Together with three data files from DATA
   they are written to a new temporary directory. Every file's SHA-256 is checked against
   PINS before anything runs. The checker uses only integers and fractions.Fraction.

2. PROPOSE (floating point, NumPy). The proof is a branch-and-bound certificate: 1134 graph
   classes of "marked" pairs, each split into boxes of squared pair distances; 62,282 leaf
   boxes in all. DATA stores the shape of both trees (every split: pair, cut). For each leaf,
   the checker needs 55 integers: the dual multipliers of a rank-three Gram relaxation. They
   are not stored (about 7 MB). This program recomputes them with the first-order method that
   produced them, then rounds them to the certificate grid. 436 leaves where the optimiser does
   not reach a safe margin keep their original integers, which are stored in DATA. The float
   code decides nothing. It proposes integers, then checks that the float margin exceeds 1e-6.
   The exact value is within 4e-8 of the float value. If a proposal falls short, it is retried
   from perturbed starts, then with longer runs or other starts. Failing that, its box is split
   in two and both halves are redone. A different machine can therefore produce different
   integers, and every such set is checked exactly in step 3.

3. CHECK (exact). With the proposed integers written as the certificate files, the checker
   replays the complete proof, in this order:
     the local test at the reference configuration: slice convexity and the energy interval;
     the seven-atom bound E7* > -16.50539, a self-contained tree of 391 leaves;
     the loss budgets;
     the reserved graph class at the target level, each leaf passing either the direct
       exclusion or the localisation test;
     the remaining 1133 classes, including the census, the diameter and edge-cap lemmas and
       the orbit (symmetry) splits.
   Any failed test raises an exception, and then no interval is printed.
"""
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'   # one core: no BLAS threads
import base64, contextlib, gzip, hashlib, json, lzma, runpy, sys, tempfile, time
from fractions import Fraction as F
from pathlib import Path
import numpy as np

T0 = F('19.82148')               # domain level of the global tree
T = F('19.82148919215476')       # target level (reserved class, localisation)
C = F('3.6839041681')            # incident loss budget 7 + 16.5053841681 - T0
Q, S, H = F('.699'), F('1.94'), F('7.6')
RESERVED = '008030508cc4a872'    # the graph class of the minimiser's marked pairs
MARGIN = 1e-6                    # float margin required of a proposal
LADDERS = {   # (iterations, start) tried in order; a leaf starts at the entry recorded for it in DATA
    'g': ((60, 'typ'), (120, 'typ'), (230, 'typ'), (460, 'def'), (460, 'typ'), (900, 'typ'), (900, 'def'),
          (1800, 'typ'), (1800, 'def')),
    'n': ((60, 'typ'), (120, 'typ'), (230, 'typ'), (230, 'protofix'), (460, 'proto'), (460, 'def'),
          (900, 'proto'), (900, 'typ'), (900, 'def'), (1800, 'proto'), (1800, 'typ'))}
EXACT_BELOW = 1e-4               # float margins below this are also checked exactly before acceptance
RETRIES = 3                      # perturbed restarts at a leaf's own ladder entry
MAX_SPLITS = 14  # Additional proposal subdivisions checked by the original exact verifier
START = time.monotonic()


def log(*a):
    print('[%5.1fs]' % (time.monotonic() - START), *a, file=sys.stderr, flush=True)


def need(ok, why):
    if not ok:
        raise ArithmeticError(why)


def blob(name):
    return lzma.decompress(base64.b85decode(DATA[name]))


def restore(path, text):
    """The file's bytes. Python source cannot hold CR characters, so CRLF records which lines of the
    package's files end in CR LF: all of them, or a list of line numbers."""
    which, lines = CRLF.get(path, ()), text.split('\n')
    return ''.join(line + ('\r\n' if which == 'all' or n in which else '\n')
                   for n, line in enumerate(lines[:-1], 1)).encode('utf-8') + lines[-1].encode('utf-8')


def unpack(root):
    """Write the checker package. Each file must match its SHA-256 in PINS (the proof package's files)."""
    files = {path: restore(path, text) for path, text in SOURCES.items()}
    files['path/rays.json'] = blob('rays')
    files['data/witness.json'] = blob('witness')
    need(set(files) == set(PINS), 'file list')
    for path, raw in files.items():
        need(hashlib.sha256(raw).hexdigest() == PINS[path], 'pinned file ' + path)
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_bytes(raw)
    # The seven-atom tree is pinned by the SHA-256 of its JSON (gzip headers carry no information).
    seven = blob('seven')
    need(hashlib.sha256(seven).hexdigest() == SEVEN_JSON_SHA256, 'pinned seven-atom tree')
    (root / 'seven').mkdir(exist_ok=True)
    (root / 'seven/seven.json.gz').write_bytes(gzip.compress(seven, mtime=0))


# ---------------------------------------------------------------- trees (exact boxes)

def varints(raw):
    out, v, shift = [], 0, 0
    for b in raw:
        v |= (b & 127) << shift
        shift += 7
        if b < 128:
            out.append((v >> 1) ^ -(v & 1))
            v, shift = 0, 0
    need(shift == 0, 'truncated varint')
    return out


def decode_tree(name, keys, orbit, caps):
    """Rebuild the tree shape and every leaf box exactly, as frontier/audit7.py will.

    Returns (data, leaves): data[key][word] = [pair, cut] for each split; leaves is a list of
    [key, word, box, group, marked, kind] in preorder. kind is a ladder index, or -1 for a
    leaf whose original integers are stored."""
    pivots = blob(name + '.pivots')
    cuts = iter(varints(blob(name + '.cuts')))
    kinds = blob(name + '.kinds')
    edges = tuple((i, j) for i in range(8) for j in range(i + 1, 8))
    data, leaves, p = {}, [], 0
    for key in keys:
        rows = bytes.fromhex(key)
        marked = tuple((rows[i] >> j) & 1 for i, j in edges)
        root = tuple((S, min(H, F(caps['table'][caps['edgekey'](rows, i, j)] + 1, 100))) if m else (Q, S)
                     for (i, j), m in zip(edges, marked))
        tree = data[key] = {}
        stack = [('', root, orbit['group'](key))]
        while stack:
            word, box, gr = stack.pop()
            k = pivots[p]
            p += 1
            if k == 28:
                leaves.append([key, word, box, gr, marked, None])
                continue
            need(k < 28, 'pivot')
            lo, hi = box[k]
            x = int((lo + hi) * 500000 + F(1, 2)) + next(cuts)
            tree[word] = [k, x]
            a, b, ga, gb = orbit['split'](box, k, F(x, 10**6), gr, not marked[k])
            stack.append((word + 'b', b, gb))
            stack.append((word + 'a', a, ga))
    need(p == len(pivots) and next(cuts, None) is None and len(kinds) == len(leaves), 'tree stream ' + name)
    for leaf, kind in zip(leaves, kinds):
        leaf[5] = -1 if kind == 255 else kind
    return data, leaves


def stored_records(name, count):
    values = varints(blob(name + '.records'))
    need(len(values) == 55 * count, 'record stream ' + name)
    return [[values[f * count + j] for f in range(55)] for j in range(count)]   # stored column by column


# ---------------------------------------------------------------- proposals (floating point)
# Parameter rows v = [M (28 centres), u (8), tau, K, beta, r (8), d (8)].
# Certificate record = [20d (8), 1e5 M (28), 1e5 u (8), 1e5 tau, 1e5 K, 1e5 beta, 1e5 r (8)].

II, JJ = np.triu_indices(8, 1)
EI = np.eye(8)[II] + np.eye(8)[JJ]
I8 = np.eye(8)
CAPF = float(C)
DTAB = np.array([1.35, 1.2, 0.9, 0.5, 0.4])


# Typical multipliers near the minimiser (means over hard leaves of the reserved class; a start only).
PROTO_M = [0.93210, 1.03242, 1.02505, 1.40689, 1.23956, 1.24291, 1.46888, 1.21021, 1.17499, 1.74326,
           1.28738, 1.28726, 2.27256, 0.93344, 2.13627, 2.37682, 1.03004, 1.65026, 2.20798, 1.03187,
           2.41686, 1.55471, 0.21443, 0.21467, 3.40795, 2.06097, 1.86301, 1.85034]
PROTO_REL = [0.63841, 1.08507, 1.09192, 1.43101, 1.5, 1.5, 1.5, 1.43888, 1.43840, 1.38748, 1.16544, 1.25710,
             -0.5, 0.53736, -0.5, -0.5, 0.57873, 1.07293, -0.5, 0.60386, -0.5, 1.04839, -0.44313, -0.41890,
             -0.5, -0.5, -0.5, -0.5]
PROTO_REST = [-0.14131, -0.27643, -0.10496, -0.06114, -0.45818, -0.21719, -0.21564, -1.05444,
              -0.18697, 0.60566, 1.99787, 0, 0, 0, 0, 0, 0, 0, 0.00800]
PROTO_D = [1.75, 1.2, 0.95, 1.0, 0.5, 0.7, 0.7, 0.45]


def seed(lo, hi, kind):
    L, mk = len(lo), lo >= 1.94
    if kind in ('proto', 'protofix'):
        M = np.where(hi - lo > 0.05, lo + np.array(PROTO_REL) * (hi - lo), np.array(PROTO_M))
        return np.c_[M, np.tile(PROTO_REST, (L, 1)), np.tile(PROTO_D, (L, 1))]
    if kind == 'def':
        return np.c_[np.where(mk, (lo + hi) / 2, 1.35), -0.4 + 0.18 * (mk @ EI - mk.sum(1)[:, None] / 4),
                     np.full(L, -0.4), np.full(L, 2.5), np.full(L, 1.8), np.zeros((L, 8)), np.ones((L, 8))]
    d = DTAB[np.minimum(mk @ EI, 4).astype(int)]
    d = d / np.sqrt((d ** 2).mean(1, keepdims=True))
    M = np.where(mk, lo + 0.334 * (hi - lo), np.where(hi - lo > 1.2, 1.15, lo + 0.396 * (hi - lo)))
    return np.c_[M, np.full((L, 8), -0.22), np.full(L, -0.2), np.full(L, 1.0), np.full(L, 2.0),
                 np.zeros((L, 8)), d]


def ascent(lo, hi, level, n, vv, free=True):
    """Preconditioned subgradient ascent of the float leaf score (momentum, RMS scaling)."""
    L, mask = len(lo), lo >= 1.94
    # Step sizes per row (each leaf's computation is independent of the other rows in its batch).
    stepv = np.c_[np.where(mask, 0.041, 0.029),
                  np.tile(np.r_[np.full(8, 0.026), 0.016, 0.064, 0.018, np.full(8, 0.04),
                                np.full(8, 0.022 if free else 0)], (L, 1))]
    best, bestv, mom, mom2 = np.full(L, -1e6), vv.copy(), 0, 0
    z = np.full((L, 28), 0.8)
    G, direct, Rm = np.zeros((L, 8, 8)), np.zeros((L, 8, 8)), np.zeros((L, 8, 8))
    for it in range(n):
        center, vs, ta, K, be, r, d = (vv[:, :28], vv[:, 28:36], vv[:, 36], vv[:, 37:38], vv[:, 38:39],
                                       vv[:, 39:47], vv[:, 47:55])
        a = d * d
        s = a.sum(1, keepdims=True)
        dd = d[:, II] * d[:, JJ]
        weights = dd * dd
        P = I8 - d[:, :, None] * d[:, None, :] / s[:, :, None]
        eta = r[:, II] + r[:, JJ]
        G[:, II, JJ] = center * dd
        G[:, JJ, II] = G[:, II, JJ]
        G0 = P @ G @ P * -0.5
        W = P @ ((vs + ta[:, None])[:, :, None] * P)
        vals, vec = np.linalg.eigh(G0 - W / 2)
        vals = np.maximum(vals[:, -3:], 0)
        X = vec[:, :, -3:] * np.sqrt(vals)[:, None, :]
        Ghat = X @ X.transpose(0, 2, 1)
        dx = np.diagonal(Ghat, axis1=1, axis2=2) / a
        Qhat = dx[:, II] + dx[:, JJ] - 2 * Ghat[:, II, JJ] / dd
        dist = 2 * (G0 * (G0 - W)).sum((1, 2)) - 2 * (vals ** 2).sum(1) - ta * ta - (vs ** 2 * a).sum(1) / s[:, 0]
        A, B, Kw = 1 + eta, be + 2 * eta, K * weights
        z = np.clip(z, 2 / 3, 1.42)
        for _ in range(2 if it else 6):          # Newton steps toward the scalar minimiser
            z3 = z * z * z
            z7 = z3 * z3 * z
            z = np.clip(z - z * (-6 * A + 3 * B * z3 - 2 * Kw * z7 * (z - center))
                        / np.maximum(42 * A - 12 * B * z3 - 2 * Kw * z7 * z, 0.01), 2 / 3, 1.42)
        zc = np.clip(z, lo, hi)

        def w(x):
            x3 = 1 / (x * x * x)
            return x3 * (A * x3 - B) + eta - Kw * (x - center) ** 2
        f, g, h = w(zc), w(hi), w(lo)
        q = np.where(f < g, zc, hi)
        q = np.where(h < np.minimum(f, g), lo, q)
        score = (np.minimum(np.minimum(f, g), h).sum(1) + K[:, 0] * dist + (be[:, 0] - 1) * level
                 - r.sum(1) * CAPF)
        better = score > best
        bestv[better] = vv[better]
        best = np.maximum(score, best)
        err = Ghat - G0
        de = np.diagonal(err, axis1=1, axis2=2)
        y = de * s / a
        b = de.sum(1)[:, None]
        g_ = y - vs
        gbar = (g_ * a).sum(1, keepdims=True) / s
        M1, M2 = Qhat - center, q - center
        direct[:, II, JJ] = M1 * M1 - M2 * M2
        direct[:, JJ, II] = direct[:, II, JJ]
        Rm[:, II, JJ] = M1
        Rm[:, JJ, II] = M1
        ag = a * g_
        da = ((direct @ a[:, :, None])[:, :, 0] - g_ * g_ / s
              - 2 * ((Rm @ ag[:, :, None])[:, :, 0] - gbar * y) / s
              + (ag * g_).sum(1, keepdims=True) / s ** 2 - 2 * (b - ta[:, None]) * y / s)
        da -= (da * a).sum(1, keepdims=True) / s
        q3 = q ** -3
        grad = np.c_[q - Qhat + (g_[:, II] + g_[:, JJ] - gbar + b - ta[:, None]) / s,
                     de - vs * a / s, b[:, 0] - ta, dist - (weights * M2 * M2).sum(1),
                     level - q3.sum(1), (1 - q3) ** 2 @ EI - CAPF, da * d]
        mom = 0.85 * mom + 0.15 * grad
        mom2 = 0.96 * mom2 + 0.04 * grad * grad
        vv = vv + stepv * mom / (np.sqrt(mom2) + 1e-8) * (1 - it / n) ** 1.5
        vv[:, 37] = np.clip(vv[:, 37], 0.04, 25)
        vv[:, 38] = np.clip(vv[:, 38], 1, 3)
        vv[:, 39:47] = np.maximum(vv[:, 39:47], 0)
        if free:
            vv[:, 47:] = np.clip(vv[:, 47:], 0.4, 1.9)
            vv[:, 47:] /= np.sqrt((vv[:, 47:] ** 2).mean(1, keepdims=True))
    return bestv


def to_grid(v):
    g = v.copy()
    g[:, 47:] = np.maximum(np.rint(20 * g[:, 47:]), 1) / 20
    g[:, :47] = np.rint(1e5 * g[:, :47]) / 1e5
    g[:, 37] = np.maximum(g[:, 37], 1e-5)
    g[:, 38] = np.maximum(g[:, 38], 1)
    g[:, 39:47] = np.maximum(g[:, 39:47], 0)
    return g


def propose(lo, hi, level, n, kind, attempt=0, chunk=1024):
    out = np.zeros((len(lo), 55))
    for i in range(0, len(lo), chunk):
        l, h = lo[i:i + chunk], hi[i:i + chunk]
        v = seed(l, h, kind)
        if attempt:      # a retry: the same start, perturbed (relative 1e-9) into another trajectory
            v *= 1 + 1e-9 * np.sin(attempt * np.arange(1, 56))
        v = ascent(l, h, level, n, v, free=kind != 'protofix')
        v[:, 47:] = np.maximum(np.rint(20 * v[:, 47:]), 1) / 20      # fix D on its grid, then refit
        out[i:i + chunk] = to_grid(ascent(l, h, level, n // 2, v, free=False))
    return out


def float_score(lo, hi, v, level, chunk=2048):
    """Float value of the leaf bound of bound/glob6.py: every scalar minimum by scan and bisection."""
    out = np.empty(len(lo))
    ts = np.linspace(0, 1, 33)

    def f(q, A, B, eta, kap, M):
        q3 = q ** -3
        return q3 * (A * q3 - B) + eta - kap * (q - M) ** 2

    def p(q, A, B, kap, M):            # q^7 f'(q)
        q3 = q * q * q
        return -6 * A + 3 * B * q3 - 2 * kap * q3 * q3 * q * (q - M)
    for c0 in range(0, len(lo), chunk):
        l, h, vv = lo[c0:c0 + chunk], hi[c0:c0 + chunk], v[c0:c0 + chunk]
        M, u, ta, K, be, r, d = (vv[:, :28], vv[:, 28:36], vv[:, 36], vv[:, 37:38], vv[:, 38:39],
                                 vv[:, 39:47], vv[:, 47:55])
        a = d * d
        s = a.sum(1, keepdims=True)
        J = I8 - d[:, :, None] * d[:, None, :] / s[:, :, None]
        Mm = np.zeros((len(l), 8, 8))
        Mm[:, II, JJ] = M * d[:, II] * d[:, JJ]
        Mm[:, JJ, II] = Mm[:, II, JJ]
        G0 = J @ Mm @ J * -0.5
        W = J @ ((u + ta[:, None])[:, :, None] * J)
        vals = np.linalg.eigvalsh(G0 - W / 2)
        F3 = (np.maximum(vals[:, -3:], 0) ** 2).sum(1)
        R0 = 2 * (G0 * (G0 - W)).sum((1, 2)) - ta * ta - (u ** 2 * a).sum(1) / s[:, 0]
        eta = r[:, II] + r[:, JJ]
        A, B, kap = 1 + eta, be + 2 * eta, K * a[:, II] * a[:, JJ]
        best = np.minimum(f(l, A, B, eta, kap, M), f(h, A, B, eta, kap, M))
        grid = l[:, :, None] + (h - l)[:, :, None] * ts
        pg = p(grid, A[:, :, None], B[:, :, None], kap[:, :, None], M[:, :, None])
        R, E, Tt = np.nonzero((pg[:, :, :-1] < 0) & (pg[:, :, 1:] >= 0))
        if len(R):
            x0, x1 = grid[R, E, Tt], grid[R, E, Tt + 1]
            Af, Bf, kf, Mf, ef = A[R, E], B[R, E], kap[R, E], M[R, E], eta[R, E]
            for _ in range(45):
                c = (x0 + x1) / 2
                neg = p(c, Af, Bf, kf, Mf) < 0
                x0, x1 = np.where(neg, c, x0), np.where(neg, x1, c)
            np.minimum.at(best, (R, E), f((x0 + x1) / 2, Af, Bf, ef, kf, Mf))
        out[c0:c0 + chunk] = best.sum(1) + K[:, 0] * (R0 - 2 * F3) + (be[:, 0] - 1) * level - r.sum(1) * CAPF
    return out


def record(v):
    d = [int(x) for x in np.rint(20 * v[47:])]
    rest = [int(x) for x in np.rint(1e5 * v[:47])]
    return d + rest[:28] + rest[28:36] + rest[36:39] + [max(0, x) for x in np.rint(1e5 * v[39:47]).astype(int).tolist()]


def serve(boxes, starts, level, ladder, exact, retries=0):
    """Propose a record for each box, starting at its ladder entry. A box that falls short at its
    own entry is retried there with perturbed starts, then moves on along the ladder.
    Returns (entry, record) per box, or None. Acceptance: float margin > MARGIN and, when the float
    margin is below EXACT_BELOW, an exact score > 0 (the function the checker uses)."""
    result, carry = [None] * len(boxes), []
    for c, (n, kind) in enumerate(ladder):
        batch, carry = [i for i, s in enumerate(starts) if s == c] + carry, []
        for attempt in range(1 + retries):
            if not batch:
                break
            lo = np.array([[float(a) for a, b in boxes[i]] for i in batch])
            hi = np.array([[float(b) for a, b in boxes[i]] for i in batch])
            v = propose(lo, hi, level, n, kind, attempt)
            failed = []
            for i, row, m in zip(batch, v, float_score(lo, hi, v, level)):
                rec = record(row)
                if m > MARGIN and (m >= EXACT_BELOW or exact(rec, boxes[i]) > 0):
                    result[i] = (c, rec)
                else:
                    failed.append(i)
            log('  ladder entry', c, (n, kind), 'attempt', attempt, 'tried', len(batch),
                'accepted', len(batch) - len(failed))
            if attempt == 0:      # only boxes that start here are retried here
                carry = [i for i in failed if starts[i] != c]
                failed = [i for i in failed if starts[i] == c]
            batch = failed
        carry += batch
    return result


RESERVED_FALLBACK = {'008030508cc4a872': {'aabaaaaaaabbabbaaaaaaaaaaababbababbbbabaaa': [3, 1319500], 'aabaaaaaaabbabbaaaaaaaaaaababbababbbbabaaaa': [30, 25, 24, 25, 8, 13, 11, 12, 96358, 103440, 97695, 162109, 149058, 144578, 156469, 108154, 114888, 183339, 115319, 148065, 226714, 103512, 185815, 241838, 136181, 111342, 254022, 128797, 213838, 165443, -19807, 120550, 364780, 186438, 104001, 224049, -25118, -18017, 215, -16172, -72492, -39996, -87833, -90998, -24630, 93972, 194962, 0, 0, 0, 0, 0, 0, 0, 0], 'aabaaaaaaabbabbaaaaaaaaaaababbababbbbabaaab': [30, 27, 20, 19, 15, 15, 15, 13, 94976, 110695, 101424, 176942, 128665, 119364, 153153, 124262, 121733, 147535, 119819, 112275, 244634, 87286, 193749, 240972, 127635, 117420, 264863, 102087, 235164, 163338, 57586, 123243, 355650, 223742, 190635, 250121, -33704, -29473, -20325, -13605, -50696, -1290, -22652, -78523, -29159, 101680, 203139, 0, 0, 0, 0, 0, 0, 0, 568], 'aabaaaaaaabbabbaaaaaababaaaaaaa': [25, 2835000], 'aabaaaaaaabbabbaaaaaababaaaaaaaa': [30, 26, 23, 20, 12, 12, 15, 13, 116107, 99555, 90002, 109476, 150801, 116660, 150402, 115106, 102216, 106563, 134930, 100262, 231502, 110294, 176110, 226236, 157588, 147026, 322326, 118053, 229025, 157762, 39454, 232905, 352031, 185819, 169111, 194350, -13605, 5, -37713, -531, -25892, -50781, -72504, -93438, -24017, 87929, 198900, 0, 0, 0, 0, 0, 0, 0, 0], 'aabaaaaaaabbabbaaaaaababaaaaaaab': [28, 27, 23, 21, 12, 14, 15, 13, 128394, 91073, 85759, 132422, 101701, 95453, 176516, 110664, 102891, 127800, 75053, 80685, 227108, 129158, 191134, 223494, 191554, 156016, 289780, 171384, 210975, 168817, 4679, 125616, 345522, 419410, 162175, 172208, -8927, 17918, -59806, -43273, -10930, 27169, -18581, -123207, -23280, 60409, 204150, 0, 0, 0, 0, 0, 0, 0, 0], 'aabaaaaaabbabbbaaaaaaababaaaaaabaabbaaaaba': [3, 1319500], 'aabaaaaaabbabbbaaaaaaababaaaaaabaabbaaaabab': [31, 27, 19, 19, 14, 14, 14, 12, 98009, 104717, 104205, 166527, 125223, 124959, 146678, 119523, 125329, 138546, 118623, 126642, 230506, 82409, 260254, 230745, 87673, 144386, 229923, 112725, 232836, 162209, 75888, 50057, 370311, 210255, 196584, 219756, -21181, -27049, -3847, -21837, -19921, -15322, -4296, -81186, -26758, 85593, 205263, 0, 0, 0, 0, 0, 0, 0, 0], 'aabaaaaaabbabbbaaaaaaababaaaaaabaabbaaaabaa': [9, 1319500], 'aabaaaaaabbabbbaaaaaaababaaaaaabaabbaaaabaaa': [37, 21, 19, 22, 8, 15, 11, 12, 96390, 101929, 98157, 130107, 123242, 134312, 136710, 113782, 125694, 184404, 117544, 173737, 222812, 104214, 236201, 238610, 114797, 117413, 237051, 127930, 218676, 175691, 12926, -80883, 363226, 198668, 141976, 199298, -11531, -30611, -420, -24674, -6009, -29634, -56838, -88220, -21271, 89016, 196728, 0, 0, 0, 0, 0, 0, 0, 0], 'aabaaaaaabbabbbaaaaaaababaaaaaabaabbaaaabaab': [31, 26, 19, 19, 14, 14, 14, 12, 98584, 105829, 104524, 126455, 131195, 131743, 141422, 120785, 125764, 169365, 117088, 124036, 227117, 80370, 259127, 232160, 90713, 149753, 231636, 117739, 232051, 175595, 68657, 51113, 378679, 204438, 176264, 213824, -27967, -20247, -7105, -27421, -5937, -19227, -6703, -79518, -25504, 75257, 206146, 0, 0, 0, 0, 0, 0, 0, 0], 'aababaaaaaaaaaababbbaaaaaaaaaaaaa': [25, 2835000], 'aababaaaaaaaaaababbbaaaaaaaaaaaaab': [29, 27, 20, 21, 13, 13, 14, 15, 98720, 92211, 101836, 163766, 106875, 118770, 158291, 114166, 124995, 159149, 79356, 94692, 217342, 104083, 210835, 274098, 172805, 151341, 214154, 143913, 215306, 150035, 48628, 58025, 328983, 372788, 185715, 192689, -34625, -6136, -29987, -38271, -62622, 39802, -9242, -88587, -28623, 72910, 196783, 0, 0, 0, 0, 0, 0, 0, 0], 'aababaaaaaaaaaababbbaaaaaaaaaaaaaa': [3, 1319500], 'aababaaaaaaaaaababbbaaaaaaaaaaaaaab': [30, 27, 20, 20, 17, 12, 13, 14, 99360, 98855, 104577, 168925, 116224, 120917, 151680, 117047, 122763, 134557, 108740, 115524, 226198, 86580, 221925, 293417, 128429, 139085, 232043, 90778, 232848, 143173, 111100, 130693, 314182, 199133, 204941, 210333, -27505, -20906, -8833, -16449, -52422, 14206, -44635, -91436, -29179, 158519, 201601, 0, 0, 0, 0, 0, 0, 0, 0], 'aababaaaaaaaaaababbbaaaaaaaaaaaaaaa': [4, 1319500], 'aababaaaaaaaaaababbbaaaaaaaaaaaaaaab': [30, 27, 19, 20, 14, 15, 15, 13, 96425, 103760, 99180, 119964, 165236, 132471, 146815, 112319, 117637, 124062, 120350, 132606, 225549, 89891, 222707, 279266, 113289, 127390, 232135, 108714, 230954, 173102, 81131, 100776, 331319, 207548, 187204, 200620, -27437, -17545, -223, -14973, -15559, -11605, -45392, -75922, -26924, 104710, 203378, 0, 0, 0, 0, 0, 0, 0, 0], 'aababaaaaaaaaaababbbaaaaaaaaaaaaaaaa': [5, 1319500], 'aababaaaaaaaaaababbbaaaaaaaaaaaaaaaab': [30, 27, 19, 21, 14, 15, 15, 13, 96744, 92419, 108498, 120076, 123032, 169520, 141483, 105127, 119872, 125994, 118286, 135759, 225939, 92199, 228702, 281206, 132915, 163742, 230153, 90566, 228317, 130710, 95443, 89143, 332220, 207829, 201606, 202007, -26257, -25354, -2449, -12789, -17169, -5138, -51496, -74616, -25430, 111469, 203939, 0, 0, 0, 0, 0, 0, 0, 0], 'aababaaaaaaaaaababbbaaaaaaaaaaaaaaaaa': [6, 1319500], 'aababaaaaaaaaaababbbaaaaaaaaaaaaaaaaaa': [29, 25, 23, 24, 10, 11, 11, 15, 100243, 99771, 101162, 174415, 128445, 142074, 151607, 116265, 121251, 175085, 102842, 125459, 195961, 95726, 212988, 279715, 144096, 147243, 214716, 119417, 230362, 144688, 149043, 164066, 302257, 163943, 199181, 199205, -26319, -24728, -4422, -9319, -126117, -14859, -69760, -95989, -29551, 130860, 190137, 0, 0, 0, 0, 0, 0, 0, 0], 'aababaaaaaaaaaababbbaaaaaaaaaaaaaaaaab': [30, 25, 20, 21, 14, 13, 14, 16, 102613, 106964, 99955, 139301, 123918, 120788, 176829, 112202, 112595, 134387, 108726, 113830, 225386, 91886, 232632, 292349, 146769, 144002, 238532, 116064, 236013, 142188, 114160, 139555, 299005, 210275, 195634, 201608, -30059, -9444, -13199, -16695, -75720, -11155, -48124, -67563, -29480, 170331, 207088, 0, 0, 0, 0, 0, 0, 0, 109100], 'aababaaaaaaaaaababbbaaaabaaaaaabaaa': [3, 1319500], 'aababaaaaaaaaaababbbaaaabaaaaaabaaab': [30, 28, 20, 18, 15, 13, 14, 14, 98598, 99671, 104509, 172268, 125891, 123469, 149154, 119966, 125850, 141776, 109403, 110512, 227857, 71232, 194739, 292502, 140203, 142931, 256561, 69189, 232893, 158698, 71522, 155989, 358971, 184702, 198694, 204750, -28978, -21938, -14460, -9012, -61093, 18205, -50869, -84152, -27769, 114982, 202231, 0, 0, 0, 0, 0, 0, 0, 0], 'aababaaaaaaaaaababbbaaaabaaaaaabaaaa': [4, 1319500], 'aababaaaaaaaaaababbbaaaabaaaaaabaaaab': [30, 27, 19, 19, 13, 16, 16, 13, 97428, 105332, 93088, 105606, 170679, 127908, 141095, 114496, 110527, 111935, 127765, 128521, 227464, 90887, 211867, 267942, 113597, 126867, 291826, 93699, 239600, 175145, 58330, 123766, 357493, 194893, 196453, 211627, -23793, -20445, -9029, -2270, 12605, -14403, -50340, -72028, -23234, 130750, 204112, 0, 0, 0, 0, 0, 0, 0, 0], 'aababaaaaaaaaaababbbaaaabaaaaaabaaaaa': [5, 1319500], 'aababaaaaaaaaaababbbaaaabaaaaaabaaaaaa': [32, 27, 21, 20, 9, 13, 14, 13, 100631, 98118, 99718, 139508, 128224, 127644, 145735, 116048, 120868, 150171, 118285, 119432, 200610, 89992, 188857, 265217, 131419, 169291, 244327, 100138, 235381, 173240, 63634, 149545, 346935, 184282, 192383, 198956, -15131, -16501, -13080, -13511, -69487, -12715, -48656, -111496, -25796, 109041, 193526, 0, 0, 0, 0, 0, 0, 0, 0], 'aababaaaaaaaaaababbbaaaabaaaaaabaaaaab': [30, 27, 19, 19, 13, 16, 16, 13, 99466, 93052, 105705, 108140, 125205, 164927, 138297, 105129, 119626, 112501, 121910, 131418, 225630, 88509, 225857, 276861, 128739, 162220, 255293, 85806, 232375, 136522, 90983, 109526, 356005, 194427, 206167, 204217, -22184, -21815, -6275, -6079, 2167, -11372, -49922, -71679, -22728, 112638, 205405, 0, 0, 0, 0, 0, 0, 0, 0], 'aababaabaaaaaaaaabbbaaaaaaaaaaaaa': [25, 2835000], 'aababaabaaaaaaaaabbbaaaaaaaaaaaaaa': [29, 25, 23, 25, 8, 10, 14, 14, 99835, 103019, 104264, 154879, 146948, 148713, 150720, 110667, 125325, 167705, 118239, 151010, 181044, 102165, 254773, 276585, 141988, 156697, 218479, 115400, 184353, 150822, 82815, 55393, 346427, 174212, 174853, 206452, -21958, -31495, -5698, -21904, -55676, -31075, -85226, -105972, -31456, 114203, 191718, 0, 0, 0, 0, 0, 0, 0, 0], 'aababaabaaaaaaaaabbbaaaaaaaaaaaaab': [30, 27, 20, 22, 13, 12, 15, 13, 99433, 89123, 106453, 133982, 103020, 126286, 154043, 100237, 123186, 136519, 76171, 112196, 221055, 117565, 259871, 272341, 168439, 154782, 222474, 147535, 186913, 146393, 77959, 51303, 352619, 360364, 156454, 186964, -17834, -1457, -17566, -44189, -18095, 33140, -33218, -80825, -26101, 76259, 196976, 0, 0, 0, 0, 0, 0, 0, 0], 'aababbabbaaaaaaaabaaaaaaaaaaabaaaaa': [3, 1319500], 'aababbabbaaaaaaaabaaaaaaaaaaabaaaaab': [32, 26, 20, 20, 15, 12, 12, 13, 100415, 98385, 99648, 169666, 101187, 104763, 155373, 103449, 107442, 139322, 76744, 84663, 246226, 97818, 263158, 283786, 117700, 114549, 242457, 130207, 281544, 116728, 88567, 64426, 283635, 334915, 162190, 162438, -21715, 1646, 3253, -4934, -46298, 23889, 26869, -79307, -18209, 90630, 208416, 0, 0, 0, 0, 0, 0, 0, 0], 'aababbabbaaaaaaaabaaaaaaaaaaabaaaaaa': [4, 1319500], 'aababbabbaaaaaaaabaaaaaaaaaaabaaaaaaa': [36, 14, 23, 24, 15, 8, 8, 16, 96433, 99917, 100155, 124094, 130693, 134917, 129887, 116967, 119463, 140247, 113632, 128589, 224672, 96398, 269262, 271038, 84613, 117083, 262902, 99286, 272576, 114527, -10922, -42013, 295828, 274294, 164751, 164781, -26383, -33902, 9654, 8764, -17574, 20747, 33263, -66198, -15196, 122150, 198029, 0, 0, 0, 0, 0, 0, 0, 0], 'aababbabbaaaaaaaabaaaaaaaaaaabaaaaaab': [32, 26, 20, 20, 14, 13, 13, 13, 98926, 99503, 90364, 111417, 163540, 118534, 150366, 107542, 101369, 115523, 106096, 98794, 228828, 94214, 259340, 272490, 102603, 125766, 270262, 124031, 276683, 164720, 44683, 50256, 325799, 293293, 144662, 158115, -18507, 2492, 879, -2629, 17724, -53, 17477, -85106, -18238, 69526, 208406, 0, 0, 0, 0, 0, 0, 0, 0], 'abaaaaababababaaaabbaaabaaaaabaabbbbaba': [3, 1319500], 'abaaaaababababaaaabbaaabaaaaabaabbbbabab': [31, 27, 20, 19, 15, 14, 14, 12, 96245, 103507, 108642, 171778, 116261, 122288, 147401, 109061, 119709, 135541, 111669, 125538, 271383, 94759, 267423, 238757, 88700, 113422, 207054, 122534, 239700, 112374, 134902, 72752, 318684, 201836, 243948, 240721, -28854, -18110, 8431, -20837, -57208, -33997, -11485, -58919, -22050, 124503, 204299, 0, 0, 0, 0, 0, 0, 0, 21403], 'abaaaaababababaaaabbaaabaaaaabaabbbbabaa': [5, 1319500], 'abaaaaababababaaaabbaaabaaaaabaabbbbabaab': [30, 27, 17, 17, 14, 17, 18, 13, 97711, 87845, 118650, 93039, 122957, 174656, 127828, 104022, 116522, 110397, 131829, 129993, 267047, 94618, 327977, 243317, 93658, 179461, 201267, 93490, 243123, 79168, 139349, 68042, 380777, 174681, 251969, 211433, -20551, -25300, 6244, -14489, 25399, -52681, -24548, -32757, -20986, 137319, 210517, 0, 0, 0, 0, 0, 0, 0, 63340], 'abaaaaababababaaaabbaaabaaaaabaabbbbabaaa': [6, 1319500], 'abaaaaababababaaaabbaaabaaaaabaabbbbabaaaa': [35, 24, 19, 20, 10, 14, 14, 9, 96751, 101137, 103219, 112853, 124950, 128514, 137033, 113092, 116805, 120954, 140847, 148078, 244227, 97610, 262897, 234880, 95132, 153405, 207298, 112233, 237026, 145165, 187996, 117865, 355127, 122679, 206409, 201751, -9221, -23127, 2122, -8531, -47527, -63763, -52326, -76781, -19889, 83823, 198070, 0, 0, 0, 0, 0, 0, 0, 8568], 'abaaaaababababaaaabbaaabaaaaabaabbbbabaaab': [31, 24, 20, 18, 13, 16, 17, 17, 97493, 97987, 93739, 130685, 125455, 125738, 173926, 108156, 116503, 110757, 117704, 118906, 257232, 102008, 287432, 243339, 116422, 140086, 226707, 150541, 244710, 142781, 130866, 84419, 345829, 193276, 240748, 242361, -31352, -4406, -5897, -34013, -38594, -49592, -21766, -54040, -29860, 136341, 205097, 0, 0, 0, 0, 0, 0, 0, 185650]}}


def fill(name, data, leaves, level, orbit, exact):
    """Give every leaf of one tree an integer record: stored, or proposed and screened.
    A leaf that no ladder entry serves is split (orbit rule of frontier/orbit7.py) and redone."""
    stored = [x for x in leaves if x[5] == -1]
    for leaf, rec in zip(stored, stored_records(name, len(stored))):
        data[leaf[0]][leaf[1]] = rec
    todo, rounds, splits = [x for x in leaves if x[5] != -1], 0, 0
    while todo:
        res = serve([x[2] for x in todo], [x[5] for x in todo], level, LADDERS[name], exact, RETRIES)
        failed = [leaf for leaf, r in zip(todo, res) if r is None]
        for leaf, r in zip(todo, res):
            if r is not None:
                data[leaf[0]][leaf[1]] = r[1]
        todo = []
        if failed:
            rounds += 1
            if name == 'n' and rounds > 4:
                pending = []
                for leaf in failed:
                    key, word = leaf[:2]
                    entries = RESERVED_FALLBACK.get(key, {})
                    if word in entries:
                        subtree = {w: row for w, row in entries.items() if w.startswith(word)}
                        data[key].update(subtree)
                        log('loaded cached exact fallback', len(subtree), 'records')
                    else:
                        pending.append(leaf)
                failed = pending
            need(rounds <= MAX_SPLITS, ('no proposal found', name, [x[:2] for x in failed][:5]))
        for key, word, box, gr, marked, _ in failed:
            # Split the widest interval whose orbit shares that interval, at its midpoint.
            options = []
            for k in range(28):
                lo, hi = box[k]
                x = int((lo + hi) * 500000 + F(1, 2))
                if all(box[i] == box[k] for i in {g[k] for g in gr}) and lo < F(x, 10**6) < hi:
                    options.append((hi - lo, -k, x))
            need(options, ('no admissible split', name, key, word))
            _, k, x = max(options)
            a, b, ga, gb = orbit['split'](box, -k, F(x, 10**6), gr, not marked[-k])
            data[key][word] = [-k, x]
            todo += [[key, word + 'a', a, ga, marked, 0], [key, word + 'b', b, gb, marked, 0]]
            splits += 1
        if failed:
            log(name, ': split', len(failed), 'leaves (round %d)' % rounds)
    return splits


def exact_scorer(root, level):
    """The exact leaf score of bound/glob6.py, set up exactly as frontier/audit7.py sets it up."""
    lib = runpy.run_path(str(root / 'bound/glob6.py'))
    g = lib['score'].__globals__
    g.update(T=level, Q=Q, H=H, S=S, C=C)
    g['support'] = runpy.run_path(str(root / 'frontier/endpoints.py'))['improve'](g['support'])
    return lib['score']


# ---------------------------------------------------------------- exact verification

def verify(root):
    """The driver of the proof package (run.py, engine A), for the trees written in root/frontier."""
    load = lambda path: runpy.run_path(str(root / path))
    sl = load('closure/slice.py')
    need(sl['T'] == T and sl['R'] == F(1, 100) and sl['MU'] == 2 and sl['G'] == F(1, 10**120), 'slice parameters')
    P, s = sl['reference']()
    interval = sl['check'](P, s)
    log('local test at the reference passed')
    load('seven/check7.py')['main']()
    log('seven-atom bound passed')
    need(7 + F('16.50539') - T < C == 7 + F('16.5053841681') - T0 and T > T0, 'loss budgets')
    lib = load('closure/shift.py')
    need(lib['T'] == T and lib['C'] == C and lib['DELTA'] == F(1, 200) and lib['ALPHA'] == F(1, 20), 'shift parameters')
    near = lib['Localizer']('A', P)
    audit = load('frontier/audit7.py')
    need(audit['RESERVED'] == RESERVED, 'partition')
    total = 0
    for name, part, handler, graphs in (('n', 'inside', near, 1), ('g', 'outside', None, 1133)):
        count, leaves, depth = audit['main']('A', root / 'frontier' / (name + '.json.gz'), T0, S, H, Q, part,
                                             localize=handler, standalone=True)
        need(count == graphs, 'graph count')
        total += leaves
        log('tree', name, 'passed:', leaves, 'leaves, depth', depth)
    localized = near.report()
    need(total >= 62282, 'leaf count')
    print('PASS 1134 graph classes,', total - localized, 'direct and', localized, 'localized, 0 unresolved.')
    return interval


def main():
    log('Python', sys.version.split()[0], 'NumPy', np.__version__)
    with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(sys.stderr):
        root = Path(tmp)
        unpack(root)
        orbit = runpy.run_path(str(root / 'frontier/orbit7.py'))
        edge = runpy.run_path(str(root / 'frontier/edge_caps.py'))
        caps = {'table': edge['table'](T0, S, root / 'bound/diameter6.py'), 'edgekey': edge['edgekey']}
        keys = json.loads(blob('keys'))
        need(len(keys) == 1133 and RESERVED not in keys and keys == sorted(set(keys)), 'graph keys')
        splits = 0
        for name, level, names in (('n', T, [RESERVED]), ('g', T0, keys)):
            data, leaves = decode_tree(name, names, orbit, caps)
            log('tree', name, 'decoded:', len(leaves), 'leaves,', sum(x[5] == -1 for x in leaves), 'with stored records')
            splits += fill(name, data, leaves, float(level), orbit, exact_scorer(root, level))
            (root / 'frontier' / (name + '.json.gz')).write_bytes(
                gzip.compress(json.dumps(data, separators=(',', ':')).encode(), mtime=0))
        log('all proposals made;', splits, 'extra splits; exact check starts')
        interval = verify(root)
    log('done')
    print(json.dumps({'interval': interval}))


# ---------------------------------------------------------------- embedded files
# SHA-256 of each checker file, as in the proof package. Exception: in data/witness.json the
# provenance URL is replaced by a citation (same coordinates).
PINS = {
    'closure/slice.py': 'caa7658f3e0ea4b0a9c65fb92bf9e124695e04c834f48b561cd699c240d26252',
    'closure/shift.py': 'ebdbca31adea3b05c8bb97090062b870f3dae6b653e1464ef6d0c837658f9618',
    'seven/check7.py': 'ebdf6ea1a948878a7ce19368fa776e73b7cb87c9da228c14454abf8cc2c6e043',
    'frontier/audit7.py': '354c53d33665396fca135a260fd370850357f5b07c58c45e80b9ea935f93669c',
    'frontier/orbit7.py': '96508e3847cc10cf83d3643ec7e06974b217621bd31f16915ae3920fa8df749e',
    'frontier/edge_caps.py': '0aa84f9418351b668455dcf52ace1a562214f8da0e00038cb76e0386a78d84cf',
    'frontier/endpoints.py': '9987d983084d3acfbf226fe2870c7d8e7aef517ab9bf0b5464f7b4da45da8301',
    'bound/glob6.py': 'b6342738d505aeab9419513f9c1434b91f3fc298e54c77c1a163e460ed134639',
    'bound/diameter6.py': '2a15cda5d02ffe12ea2927ef22d1644531eb7a700935d97ef54d4eb9c6d513b8',
    'bound/matching.py': '5ddc37ec52792f6304d503fc8520c0daae147e8c6380735cf674417ea4b565a0',
    'path/path_certificate.py': '9aa417e50d95f2510600f2968966cb4a49cba45eb22f432d0e72ba68f76c3371',
    'path/row_filter.py': 'bda596275a676ca76713ae0854cccc9f55a654c5225b9ea55c6adf9ef52aad21',
    'path/rays.json': '8b2d0bf387d5e3e7a0af9ce41bcff84197434fd904d34419462e72e4acc42b39',
    'data/witness.json': 'dc08be70e5f1c9fca36cfb89ab20d16c2e3f082f3f34330824ddd7b071b4c9d4',
}
SEVEN_JSON_SHA256 = 'f0f2e41792ec1e584de6ebee15cfac4d6eac03912c5d8057afd328c283a5b7bd'

# The exact checker: twelve files of the proof package, verbatim (line ends: see restore).
CRLF = {'seven/check7.py': 'all', 'frontier/orbit7.py': [96]}
SOURCES = {}

# ============================== closure/slice.py
SOURCES['closure/slice.py'] = '"""Uniform projected Hessian and local energy test. Python 3.10+, standard library.\nThe input P uses the rational data of Xinze Li cited in data/witness.json.\nRun directly for a local test only. The global driver is run.py.\n"""\nfrom fractions import Fraction as F\nfrom itertools import combinations, permutations\nfrom pathlib import Path\nimport json\n\nROOT=Path(__file__).resolve().parents[1]\nI=range(8)\nK=range(3)\nN=range(24)\nR=F(1,100)\nG=F(1,10**120)\nMU=F(2)\nT=F(\'19.82148919215476\')\n\ndef require(x,msg):\n    if not x:\n        raise ArithmeticError(msg)\n\ndef reference():\n    rows = [[0, 0, 0], [197077124690318966930204287374858869557290632003662474197756566646754494592789569763578636970362049403668205301680386752729037, 0, 0], [140823026247280128997488840192342235421715477244844709125307556114219258104836178550063099335572107112206113581393806636590887, 81777989494397035805083284751424785026663376953437606075001734114275796905083990120359239036637086587408462742927033963951114, 0], [98529864106206958078786682343795300461020930604639160143890071444939037114470095800978487524527556824540733601548672823979475, -11036867414421452664536641592364210642049492557853588445735945769582642518549312877016662675811278567137191245918244009040417, 0], [57059187304261388819051460559866509453927076533610313562777955594707857366350640545146809342720440161707556915885149486659269, 64488501766852133724023468175955838020894889810711414354300918108921125624004856287272099392315831121244954695292205915014013, -50118249628374829838152183364853639388962051491253465600678626636315596298440639002195872833901411464227433035048195346794688], [57059187304261388819051460559866509453927076533610313562777955594707857366350640545146809342720440161707556915885149486659269, 64488501766852133724023468175955838020894889810711414354300918108921125624004856287272099392315831121244954695292205915014013, 50118249628374829838152183364853639388962051491253465600678626636315596298440639002195872833901411464227433035048195346794688], [143199772048070168599286150178437526525961086479692600343100162315844238611328471395380511535124891237694717411307195682281677, 24259446969113924864909531439614457694099514398180170048786498447731345838621968258987644581441684242222078629041664838935983, -81027914817811627828328820457062606984904288053110265455291439854102864805556758600195895019148122975441461231731266830473063], [143199772048070168599286150178437526525961086479692600343100162315844238611328471395380511535124891237694717411307195682281677, 24259446969113924864909531439614457694099514398180170048786498447731345838621968258987644581441684242222078629041664838935983, 81027914817811627828328820457062606984904288053110265455291439854102864805556758600195895019148122975441461231731266830473063]]\n    scale = 11224620483093729814335330496791795162324111106139867534404095458829040055658612470879232271125090807143055531250165319573538567333\n    require(scale**6 <= 2*10**780 < (scale+1)**6, \'scale\')\n    return [[F(x,10**125) for x in row] for row in rows], F(scale,10**130)\n\ndef positive(M):\n    # Floor and subtract 24 grid units on the diagonal. For a symmetric\n    # matrix all entry errors <1 imply operator norm of error <=24.\n    require(M==list(map(list,zip(*M))) and len(M)==24,\'matrix symmetry\')\n    H=[[x*10**10//1-24*(i==j) for j,x in enumerate(row)] for i,row in enumerate(M)]\n    prev=1\n    for k in N:\n        pivot=H[k][k]\n        require(pivot>0,(\'nonpositive leading minor\',k+1))\n        for i in range(k+1,24):\n            for j in range(k+1,24):\n                x,r=divmod(pivot*H[i][j]-H[i][k]*H[k][j],prev)\n                require(r==0,\'nonexact fraction-free division\')\n                H[i][j]=x\n        prev=pivot\n\ndef f(q):\n    return 12*(q**-4-q**-7)\n\ndef g(q):\n    return 24*(7*q**-8-4*q**-5)\n\ndef check(P,scale):\n    d=F(3,200)\n    require(2*R**2<d*d and R==F(1,100) and MU>0,\'radius\')\n    E=U=F(0)\n    grad=[F(0)]*24\n    H=[[F(0)]*24 for _ in N]\n    marked=set()\n    positive_terms=0\n    for i,j in combinations(I,2):\n        v=[P[i][k]-P[j][k] for k in K]\n        q=sum(x*x for x in v)\n        gap=d*(1+q)+d*d\n        a,b=q-gap,q+gap\n        require(a>0 and b<5 and abs(q-F(\'1.94\'))>gap,\'pair interval\')\n        if q>F(\'1.94\'):\n            marked.add((i,j))\n        # Signs of the derivatives are the signs of 7-4h^3 and 20h^3-56.\n        require((7-4*a**3)*(7-4*b**3)>0 and (20*a**3-56)*(20*b**3-56)>0,\n                \'monotonicity\')\n        lower=min(f(a),f(b))\n        c=min(g(a),g(b))\n        if c>=0:\n            # (x+y)^2 >= (15/16)x^2 -15 y^2, |y|<=d*||u||.\n            lower-=15*c*d*d\n            along=F(15,16)*c\n            positive_terms+=1\n        else:\n            # ||ww^T-vv^T|| <= gap, where w is the displaced pair vector.\n            lower+=c*gap\n            along=c\n        for k in K:\n            for l in K:\n                h=lower*(k==l)+along*v[k]*v[l]\n                for x,y,t in ((i,i,1),(i,j,-1),(j,i,-1),(j,j,1)):\n                    H[3*x+k][3*y+l]+=t*h\n            grad[3*i+k]+=f(q)*v[k]\n            grad[3*j+k]-=f(q)*v[k]\n        E+=q**-6-2*q**-3\n        r2=q*scale**2\n        U+=4*(r2**-6-r2**-3)\n    require(positive_terms==19 and len(marked)==9,\'pair classes\')\n    Z=[[] for _ in range(6)]\n    for x,y,z in P:\n        for row,block in zip(Z,((1,0,0),(0,1,0),(0,0,1),(0,-z,y),(z,0,-x),(-y,x,0)),strict=True):\n            row.extend(block)\n    positive([[H[i][j]+100*sum(z[i]*z[j] for z in Z)-MU*(i==j) for j in N] for i in N])\n    require(sum(x*x for x in grad)<G*G and G<MU*R/2,\'ambient gradient\')\n    # The three anchor vectors retain independent directions throughout the ball.\n    require(P[0]==[0,0,0] and P[1][1:]==[0,0] and P[2][2]==0 and\n            min(P[1][0],P[2][1],P[7][2])>F(4,5),\'reference rank\')\n    require(max(sum(u*u for u in P[i]) for i in (1,2,7))<4 and\n            (2+d)**3-8<F(4,5)**3,\'affine span\')\n    flip=(0,1,2,3,5,4,7,6)\n    require(all([x,y,-z]==P[flip[i]] for i,(x,y,z) in enumerate(P)),\'reflection\')\n    autos=[p for p in permutations(I) if all(tuple(sorted((p[i],p[j]))) in marked for i,j in marked)]\n    require(autos==[tuple(I),flip],\'marked automorphisms\')\n    lower=E-G*G/(2*MU)\n    power=10**180\n    L=lower*power//1\n    B=U*power//1+1\n    require(F(L,power)<lower<=min(E,U) and max(E,U)<F(B,power)<-T and B-L==1,\'endpoint rounding\')\n    def render(v):\n        return \'-\'+str(-v//power)+\'.\'+str(-v%power).zfill(180)\n    pair=[render(L),render(B)]\n    require([F(x) for x in pair]==[F(L,power),F(B,power)],\'conversion\')\n    print(\'PASS uniform slice curvature > 2 on radius 1/100, gradient < 1e-120.\')\n    print(\'PASS reference, rational witness, full affine span and marked symmetry tests.\')\n    return pair\n\nif __name__==\'__main__\':\n    check(*reference())\n    print(\'Local test only. A global conclusion requires coverage and alignment.\')\n'

# ============================== closure/shift.py
SOURCES['closure/shift.py'] = r'''"""Localize an unresolved LJ8 cell by a second rank-three inequality.
The caller supplies the ACTUAL cell after all symmetry reductions.
No paths or floating margins from a previous calculation are inputs.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from math import lcm
import hashlib, runpy

ROOT = Path(__file__).resolve().parents[1]
V = range(8)
EDGES = tuple(combinations(V,2))
P = (3,2,4,5,1,7,6,0)  # graph index -> reference index
T = F('19.82148919215476')
C = F('3.6839041681')
ALPHA, DELTA = F(1,20), F(1,200)
S = 100000

def need(ok,why):
    if not ok:
        raise ArithmeticError(why)

def transpose(X):
    return list(map(list,zip(*X,strict=True)))

def mul(X,Y):
    cols = transpose(Y)
    return [[sum(x*y for x,y in zip(r,c,strict=True)) for c in cols] for r in X]

def norm2(X):
    return sum(q*q for row in X for q in row)

def gram(X,d,J):
    Y = mul(J,[[d[i]*x for x in X[i]] for i in V])
    A = mul(transpose(Y),Y)
    for i in range(3):
        A[i][i] -= 1
    # All three pivots must be strictly positive.
    for k in range(3):
        need(A[k][k]>0,'reference singular value')
        for i in range(k+1,3):
            for j in range(k+1,3):
                A[i][j] -= A[i][k]*A[k][j]/A[k][k]
    return mul(Y,transpose(Y))

class Localizer:
    def __init__(self,engine,ref):
        need(engine in ('A','F') and tuple(sorted(P))==tuple(V),'engine or permutation')
        self.X=[ref[i] for i in P]
        self.engine=engine
        self.records={}
        if engine=='A':
            lib=runpy.run_path(str(ROOT/'bound'/'glob6.py'))
            better=runpy.run_path(str(ROOT/'frontier'/'endpoints.py'))['improve']
            self.scalar=better(lib['support'])
            self.eigen=lib['base']['top_square_upper']
        else:
            lib=runpy.run_path(str(ROOT/'bound'/'second6.py'))
            better=runpy.run_path(str(ROOT/'frontier'/'fast7.py'))['make_scalar']
            self.scalar=better(lib['scalar'])
            self.eigen=lib['top_squares']

    def spectral(self,M,d):
        need(M==transpose(M) and all(sum(a*b for a,b in zip(row,d))==0 for row in M),
             'symmetry or kernel')
        if self.engine=='A':
            # Each floor error is below 1, so 8I covers the operator norm.
            h=10**12
            A=[[v*h//1+8*int(i==j) for j,v in enumerate(row)] for i,row in enumerate(M)]
            return F(self.eigen(A),h*h)
        den=lcm(*(v.denominator for row in M for v in row))
        return self.eigen([[int(v*den) for v in row] for row in M],den)

    def __call__(self,key,word,row,box,unit):
        need(key=='008030508cc4a872' and word not in self.records,'leaf identity')
        need(len(row)==55 and len(box)==28 and unit==(1 if self.engine=='A' else 3000000),
             'leaf format')
        b,m,u0 = row[:8],row[8:36],row[36:44]
        tau0,k,beta = row[44:47]
        r = row[47:]
        d = [F(v,20) for v in b]
        u = [F(v,S) for v in u0]
        tau = F(tau0,S)
        need(min(d)>=F(2,5) and min(r)>=0 and k>0 and beta>=S,'far signs')
        need(0<DELTA<1 and DELTA**2<2*(1-DELTA)*min(d)**2*F(1,100)**2,'alignment')
        z=sum(v*v for v in d)
        J=[[int(i==j)-d[i]*d[j]/z for j in V] for i in V]
        Z=gram(self.X,d,J)
        A=[[F(0)]*8 for i in V]
        D=[[int(i==j)*(u[i]+tau) for j in V] for i in V]
        costs=0
        for (i,j),(lo,hi),x in zip(EDGES,box,m,strict=True):
            A[i][j]=A[j][i]=-d[i]*d[j]*F(x,2*S)
            factor=b[i]*b[j]
            costs+=self.scalar(lo,hi,k,x,beta,r[i]+r[j],factor if unit==1 else factor**2)
        G0=mul(mul(J,A),J)
        W=mul(mul(J,D),J)
        shifted=[[G0[i][j]-W[i][j]/2-ALPHA*Z[i][j] for j in V] for i in V]
        trace=sum(G0[i][j]*(G0[i][j]-W[i][j]) for i in V for j in V)
        pen=tau**2+sum((x*y)**2 for x,y in zip(d,u))/z
        rank=(2*trace-pen+2*ALPHA*(DELTA**2-norm2(Z))
              -2*self.spectral(shifted,d)/(1-ALPHA))
        margin=F(beta-S,S)*T-C*F(sum(r),S)+F(costs,10**9)+F(k,S)*rank
        need(margin>0,('unresolved far region',word,margin*10**9//1))
        self.records[word]=margin
        return margin

    def report(self):
        need(self.records,'no local leaf for the witness')
        h=hashlib.sha256(''.join(w+'\n' for w in sorted(self.records)).encode()).hexdigest()
        print('Localized leaves',len(self.records),'minimum far margin in billionths',
              min(self.records.values())*10**9//1,'path digest',h,flush=True)
        print('Weighted Gram distance < 1/200 implies ordinary alignment error < 1/100.')
        return len(self.records)
'''

# ============================== seven/check7.py
SOURCES['seven/check7.py'] = r'''"""Check E7* > -16.50539 in three dimensions. Standard library, Python 3.10+.
Arithmetic adapted from the project's previous rank-three and orbit checkers.
No external cluster bound is used.
"""
from math import comb,hypot,copysign
from heapq import heappop,heappush
from itertools import combinations_with_replacement
from pathlib import Path
import gzip,json
from functools import lru_cache
from itertools import combinations,permutations,product

V=range(7)
pairs=tuple(combinations(V,2))
number={(i,j):n for n,(i,j) in enumerate(pairs)}
number.update({(j,i):n for n,(i,j) in enumerate(pairs)})


def need(ok):
    if not ok:
        raise ArithmeticError("symmetry subdivision failed")


def group(mask):
    """Use bytes, an iterable of seven integer bitmasks or a hex mask."""
    return _group(bytes.fromhex(mask) if isinstance(mask,str) else bytes(map(int,mask)))


@lru_cache(maxsize=2048)
def _group(rows):
    need(len(rows)==7 and all(not rows[i]>>i&1 for i in V))
    need(all((rows[i]>>j&1)==(rows[j]>>i&1) for i,j in pairs))
    nbr=[{j for j in V if rows[i]>>j&1} for i in V]
    classes={}
    for i in V:
        sig=tuple(sorted((len(nbr[j]),len(nbr[i]&nbr[j])) for j in nbr[i]))
        classes.setdefault(sig,[]).append(i)
    flat=sum(classes.values(),[])
    edges=[(i,j) for i,j in pairs if j in nbr[i]]
    maps=[]
    for block in product(*(permutations(g) for g in classes.values())):
        p=dict(zip(flat,sum(block,())))
        # A bijection that takes every edge to an edge preserves all pairs' colors.
        if all(p[j] in nbr[p[i]] for i,j in edges):
            maps.append(bytes(number[p[i],p[j]] for i,j in pairs))
    need(maps and bytes(range(21)) in maps)
    return tuple(maps)


def orbit(gr,k):
    need(0<=k<21)
    positions={p[k] for p in gr}
    need(k in positions)
    fixed=gr if len(positions)==1 else tuple(p for p in gr if p[k]==k)
    return sorted(positions),fixed


def split(box,k,m,gr,short):
    """Exact checker helper. Return left, right, left_group, right_group."""
    positions,fixed=orbit(gr,k)
    lo,hi=box[k]
    need(lo<m<hi and all(box[i]==box[k] for i in positions))
    left,right=list(box),list(box)
    for i in ([k] if short else positions):
        left[i]=(lo,m)
    for i in (positions if short else [k]):
        right[i]=(m,hi)
    kind=type(box)
    return kind(left),kind(right),(fixed if short else gr),(gr if short else fixed)


def canonical(graph):
    """Canonical relabeling by degree, neighbor colors and within-color search."""
    n = len(graph)
    colors = [row.bit_count() for row in graph]
    for _ in range(n):
        labels = []
        for i, row in enumerate(graph):
            neighbors = sorted(colors[j] for j in range(n) if (row >> j) & 1)
            labels.append((colors[i], tuple(neighbors)))
        ids = {label: i for i, label in enumerate(sorted(set(labels)))}
        old = len(set(colors))
        colors = [ids[label] for label in labels]
        if len(ids) == old:
            break
    choices = []
    for color in sorted(set(colors)):
        group = tuple(i for i in range(n) if colors[i] == color)
        # Transposing vertices with identical external neighborhoods changes nothing.
        twins = all((graph[i] | (1 << i) | (1 << j)) ==
                    (graph[j] | (1 << i) | (1 << j)) for i, j in combinations(group, 2))
        choices.append((group,) if twins else permutations(group))
    least = None
    for parts in product(*choices):
        order = sum(parts, ())
        rows = tuple(sum(1 << b for b, j in enumerate(order) if (graph[i] >> j) & 1)
                     for i in order)
        if least is None or rows < least:
            least = rows
    return least


def all_graphs():
    """Augment by a vertex of minimum degree. Every graph has such a vertex."""
    graphs = {(0,)}
    for n in range(1, 7):
        new = set()
        for graph in graphs:
            degrees = [row.bit_count() for row in graph]
            for row in range(1 << n):
                d = row.bit_count()
                if d > min(degrees)+1:
                    continue
                if any(deg + ((row >> j) & 1) < d for j, deg in enumerate(degrees)):
                    continue
                extension = tuple(v | (((row >> j) & 1) << n) for j, v in enumerate(graph))
                new.add(canonical(extension + (row,)))
        graphs = new
    return sorted(graphs)



from fractions import Fraction as F
T,S,H,Q=map(F,('16.50539','1.97','4.23','.68'))

vertices=range(7)
EDGES=edges=pairs
scale,grid=10**5,10**9
C=21-T

def require(ok,message='bound'):
    if not ok: raise ArithmeticError(message)

def loss(q):
    return (1 - q**-3)**2


def unique(pairs):
    out=dict(pairs)
    require(len(out)==len(pairs),"duplicate JSON key")
    return out


@lru_cache(None)
def profile():
    # Lower polyline in the sum of two squared separations. Each
    # segment is encoded by its slope, then its intercept.
    knots = [(F(a),F(b)) for a,b in (("2.83",".693"),("3.15",".806"),("3.80",".910"))]
    start=F(".91")
    for j,(m,b) in enumerate(knots):
        require((m/2)**3>F(7,4))
        for i in range(1000):
            x,y=1+(m/2-1)*i/1000,1+(m/2-1)*(i+1)/1000
            require(loss(x)+loss(m-y)>=b)
            if j==0:
                require(2*(loss(x)-start*y)>=b-start*m)
    lines=[(start, knots[0][1]-start*knots[0][0])]
    for (x,y),(a,b) in zip(knots,knots[1:]):
        slope=(b-y)/(a-x)
        lines.append((slope,y-slope*x))
    lines.append((F(0),knots[-1][1]))
    require(all(t[0]>=u[0] for t,u in zip(lines,lines[1:])))
    return lines

@lru_cache(None)
def cost(w,r):
    # Minimize w*q+r*loss(q), q>0. The derivative increases up to
    # 1 and is nonnegative thereafter. Round both terms downward.
    require(w>=0 and 0<r<=1)
    if w==0:
        return F(0)
    a,b=F(0),F(1)
    for _ in range(18):
        z=(a+b)/2
        if w*z**7+6*r*(z**3-1)<0:
            a=z
        else:
            b=z
    return w*a+r*loss(b)

@lru_cache(None)
def total(slopes,r):
    W=sum(slopes)
    if not W:
        return F(0)
    return sum(cost(2*x*y/W,r) for x,y in combinations(slopes,2))

def bernstein(coeff, a, b):
    """Degree eight coefficients in the Bernstein basis on [a,b]."""
    power = [sum(coeff[j] * comb(j, i) * a**(j-i) for j in range(i, 9))
             * (b-a)**i for i in range(9)]
    return tuple(sum(power[i] * F(comb(k, i), comb(8, i)) for i in range(k+1))
                 for k in range(9))


def halves(row):
    """de Casteljau subdivision at the midpoint."""
    left, right = [row[0]], [row[-1]]
    while len(row) > 1:
        row = tuple((a+b)/2 for a, b in zip(row, row[1:]))
        left.append(row[0])
        right.append(row[-1])
    return tuple(left), tuple(reversed(right))


def ratio_floor(coeff, a, b):
    """Lower bound for P(q)/q^6, within 10^-10 of an attained upper bound."""
    num = bernstein(coeff, a, b)
    den = bernstein([0]*6 + [1, 0, 0], a, b)
    heap = []

    def insert(p, d):
        require(min(d) > 0, "denominator sign")
        ratios = [x/y for x, y in zip(p, d)]
        heappush(heap, (min(ratios), p, d))
        return min(ratios[0], ratios[-1])

    upper = insert(num, den)
    while upper - heap[0][0] > F(1, 10**10):
        _, p, d = heappop(heap)
        for num_part, den_part in zip(halves(p), halves(d)):
            upper = min(upper, insert(num_part, den_part))
    return heap[0][0]


def jacobi_proposals(matrix):
    """Approximate the largest three eigenvalues. Accuracy is checked separately."""
    a = [list(map(float, row)) for row in matrix]
    for _ in range(12):
        changed = False
        for i, j in EDGES:
            u = a[i][j]
            if abs(u) < .01:
                continue
            changed = True
            z = (a[j][j]-a[i][i])/(2*u)
            t = copysign(1, z)/(abs(z)+hypot(1, z))
            c = 1/hypot(1, t)
            s = c*t
            a[i][i] -= t*u
            a[j][j] += t*u
            a[i][j] = a[j][i] = 0.
            for h in range(7):
                if h != i and h != j:
                    x, y = a[h][i], a[h][j]
                    a[i][h] = a[h][i] = c*x-s*y
                    a[j][h] = a[h][j] = s*x+c*y
        if not changed:
            break
    return sorted((max(0, int(a[i][i])) for i in range(7)), reverse=True)[:3]


def larger_count(matrix, limit):
    """Inertia of limit*I - matrix via leading principal minors. Retry zero pivots."""
    rows = [[(limit if i == j else 0)-matrix[i][j] for j in range(7)] for i in range(7)]
    previous = 1
    count = 0
    for k in range(7):
        pivot = rows[k][k]
        if pivot == 0:
            return None
        count += (pivot < 0) != (previous < 0)
        for i in range(k+1, 7):
            for j in range(i, 7):
                # Fraction-free elimination. The symmetric upper triangle suffices.
                numerator = pivot*rows[i][j] - rows[k][i]*rows[k][j]
                rows[i][j], remainder = divmod(numerator, previous)
                require(remainder == 0, "nonintegral Bareiss step")
        previous = pivot
    return count


def top_square_upper(matrix):
    total = 0
    for index, hint in enumerate(jacobi_proposals(matrix)):
        for slack in (4, 9, 21, 43, 81, 163, 327, 655, 1311):
            bound = hint + slack
            count = larger_count(matrix, bound)
            if count is not None and count <= index:
                total += bound**2
                break
        else:
            raise ArithmeticError("No verified eigenvalue enclosure")
    return total


@lru_cache(120000)
def support(lo, hi, k, center, beta, eta, product):
    """Integer lower bound for grid*min(F), exact at every decision.

    With Z = scale*20^4 and m = center/scale, the function is
    Z*F(q) = A*q^-6 - B*q^-3 + E - K*(q-m)^2.
    A Newton iterate proposes a tangent point. Every bound is then
    evaluated with integers, falling back to rational Bernstein bounds.
    """
    s, w = scale, 20**4
    Z, A, B, E, K = s*w, (s+eta)*w, (beta+2*eta)*w, eta*w, k*product**2
    left, ld = lo.numerator, lo.denominator
    right, rd = hi.numerator, hi.denominator

    def value(x, d):
        # Exact floor of grid*F(x/d), after clearing denominators.
        x3, d3 = x**3, d**3
        x6 = x3*x3
        num = (A*d3*d3-B*d3*x3+E*x6)*(d*s)**2-K*(s*x-center*d)**2*x6
        return (grid*num)//(Z*x6*(d*s)**2)

    def convex(x, d):
        return 42*A*d**8 > 12*B*x**3*d**5 + 2*K*x**8

    bound = min(value(left, ld), value(right, rd))
    if not convex(left, ld):
        return bound
    z, bf, kf, mf = .78, B/A, K/A, center/s
    for _ in range(12):
        z3 = z*z*z
        z7 = z3*z3*z
        h = 42-12*bf*z3-2*kf*z7*z
        if h <= 0:
            break
        z = min(1.55, max(.65, z-z*(-6+3*bf*z3-2*kf*(z-mf)*z7)/h))
    d = 10**10
    x = round(z*d)
    if x > 0 and convex(x, d):
        # slope = F'(x/d) = num/den. Minimize its tangent on [lo,hi].
        num = (-6*A*d**7+3*B*d**4*x**3)*d*s-2*K*(x*s-center*d)*x**7
        den = Z*x**7*d*s
        if abs(num)*10**5 <= den:
            p, t = (left, ld) if num >= 0 else (right, rd)
            change = (grid*num*(p*d-t*x))//(den*t*d)
            return min(bound, value(x, d)+change)
    a, b, e, c, m = F(A,Z), F(B,Z), F(E,Z), F(K,Z), F(center,s)
    fallback = ratio_floor([a,0,0,-b,0,0,e-c*m*m,2*c*m,-c], lo, hi)
    return (grid*fallback)//1



def rank_bound(d, centers, u, tau):
    # d stores 20 times the diagonal of D. R = s J with s = sum(d_i^2).
    s = sum(x*x for x in d)
    R = [[(s if i == j else 0)-d[i]*d[j] for j in vertices] for i in vertices]
    M = [[0]*7 for _ in vertices]
    for z, (i, j) in zip(centers, edges, strict=True):
        M[i][j] = M[j][i] = -d[i]*z*d[j]

    def mul(A, B):
        return [[sum(a*b for a, b in zip(row, col)) for col in zip(*B)] for row in A]

    unit = 2*400*s*s*scale
    ref = mul(mul(R, M), R)
    shift = mul([[400*R[i][j]*(u[j]+tau) for j in vertices] for i in vertices], R)
    shifted = [[ref[i][j]-shift[i][j] for j in vertices] for i in vertices]
    trace = sum(ref[i][j]*(ref[i][j]-2*shift[i][j]) for i, j in
                ((i, j) for i in vertices for j in vertices))
    penalty = s*tau*tau + sum((x*y)**2 for x, y in zip(d, u))
    return (F(2*(trace-top_square_upper(shifted)), unit**2)
            - F(penalty, s*scale**2))


def score(line, box):
    require(len(line) == 45, "leaf length")
    d, centers, u = line[:7], line[7:28], line[28:35]
    tau, k, beta, r = line[35], line[36], line[37], line[38:]
    require(min(d) > 0 and min(r) >= 0 and k > 0 and beta >= scale, "sign")
    costs = sum(support(lo, hi, k, z, beta, r[i]+r[j], d[i]*d[j])
                for (lo, hi), z, (i, j) in zip(box, centers, edges, strict=True))
    return ((F(beta, scale)-1)*T-C*F(sum(r), scale)+F(costs, grid)
            + F(k, scale)*rank_bound(d, centers, u, tau))



def improve(old):
    @lru_cache(120000)
    def lower(lo,hi,k,center,beta,eta,product):
        s,w=100000,20**4
        A,B,E,K=(s+eta)*w,(beta+2*eta)*w,eta*w,k*product**2
        def nonneg(q):
            x,y=q.numerator,q.denominator
            return (-6*A*y**7+3*B*x**3*y**4)*y*s >= 2*K*(x*s-center*y)*x**7
        def convex(q):
            x,y=q.numerator,q.denominator
            return 42*A*y**8 >= 12*B*x**3*y**5+2*K*x**8
        def value(q):
            x,y=q.numerator,q.denominator
            return ((A*y**6-B*y**3*x**3+E*x**6)*(y*s)**2-K*(s*x-center*y)**2*x**6)*10**9//(s*w*x**6*(y*s)**2)
        # q^8 f'' decreases strictly. If f'(lo)>=0 there is no
        # interior minimum. If convex to hi with f'(hi)<0, f decreases.
        if nonneg(lo):
            return min(value(lo),value(hi))
        if convex(hi) and not nonneg(hi):
            return value(hi)
        return old(lo,hi,k,center,beta,eta,product)
    return lower

support=improve(support)

def main():
    require(0<Q<1<S<H and min(loss(Q),6*loss(S))>C+F(1,10**6),'thresholds')
    margins=[]
    for lines in combinations_with_replacement(profile(),5):
        slopes,intercepts=zip(*lines)
        margins.append(loss(H)+sum(slopes)*H/2+sum(intercepts)+total(slopes,F(1))-C)
    require(len(margins)==56 and min(margins)>F(1,10**6),'diameter')
    print('Diameter bound',H,'margin in billionths',min(margins)*grid//1)
    masks={bytes(g).hex():g for g in all_graphs() if sum(x.bit_count() for x in g)<=10}
    data=json.loads(gzip.decompress(Path(__file__).with_name('seven.json.gz').read_bytes()),object_pairs_hook=unique)
    require(len(masks)==40 and data.keys()==masks.keys(),'inventory')
    n=0
    worst=None
    maxdepth=0
    for key,g in masks.items():
        tree=data[key]
        marked=tuple(g[i]>>j&1 for i,j in pairs)
        initial=tuple((S,H) if yes else (Q,S) for yes in marked)
        stack=[('',initial,group(key))]
        while stack:
            w,box,gr=stack.pop()
            row=tree.pop(w)
            require(type(row) is list and all(type(x) is int for x in row),'record')
            if len(row)==2:
                k,x=row
                require(0<=k<21,'pivot')
                left,right,lg,rg=split(box,k,F(x,10**6),gr,not marked[k])
                stack.extend(((w+'a',left,lg),(w+'b',right,rg)))
            else:
                margin=score(row,box)
                require(margin>0,('failed leaf',key,w,margin*grid//1))
                n+=1
                maxdepth=max(maxdepth,len(w))
                if worst is None or margin<worst[0]:
                    worst=margin,key,w
        require(not tree,'unreachable records')
    print('PASS E7* >',-T,'graphs',len(masks),'leaves',n,'depth',maxdepth,
          'least margin in billionths',worst[0]*grid//1,'at',worst[1:])

if __name__=='__main__': main()
'''

# ============================== frontier/audit7.py
SOURCES['frontier/audit7.py'] = r'''"""Exact checks of a global LJ8 exclusion certificate. Python 3.10+.
Usage: python -I -O audit7.py A|B|F file.gz T S H Q plain|caps|orbit|outside|inside
The rule and all four parameters are part of the certificate.
"""
import sys, runpy, gzip, json, hashlib
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent if (HERE.parent/'bound'/'glob6.py').is_file() else HERE.parents[1]/'LJ8'
BOUND=ROOT/'bound'
EDGES=tuple(combinations(range(8),2))
RESERVED='008030508cc4a872'

def require(test,msg):
    if not test:
        raise ArithmeticError(msg)

def decode(pairs):
    d=dict(pairs)
    require(len(d)==len(pairs),'repeated key')
    return d

def loss(x):
    return (1-x**-3)**2

def main(engine,path,T,S,H,Q,rule,watch=None,*,localize=None,standalone=False):
    require(engine in ('A','B','F') and rule in ('plain','caps','orbit','outside','inside'),'mode')
    require(all(type(x) is F for x in (T,S,H,Q)),'exactness')
    # In standalone mode T is the common *domain* parameter. The independently
    # verified 7-particle bound at the tighter witness energy implies BOTH
    # the incident budget below and the total budget 28-T (see closure/proof.md).
    CAP=7+F('16.5053841681')-T
    level=T
    if standalone:
        require(T==F('19.82148') and rule in ('outside','inside'),'domain level')
        target=F('19.82148919215476')
        require(7+F('16.50539')-target<CAP and target>T,'budget transfer')
        require((localize is not None)==(rule=='inside'),'mode mismatch')
        if rule=='inside':
            level=target
    require(0<Q<1<S<H and 0<T<28 and 0<CAP<7 and loss(Q)>CAP,'separation')
    degree=int(CAP//loss(S))
    require(0<=degree<=7 and (degree+1)*loss(S)>CAP,'degree')
    raw=Path(path).read_bytes()
    data=json.loads(gzip.decompress(raw),object_pairs_hook=decode)
    print(engine,rule,T,S,H,Q,degree,'sha256',hashlib.sha256(raw).hexdigest(),flush=True)
    part=rule if rule in ('outside','inside') else None
    if localize is not None:
        require(standalone and part=='inside' and level==F('19.82148919215476') and watch is None,
                'localization is reserved for the target-level inside calculation')
    inventory=data
    if part:
        require((S,H,Q)==(F('1.94'),F('7.6'),F('.699')),'partial cutoff')
        require(F('19.82148')<=T<=F('19.83'),'partial range')
        if part=='outside':
            require(T==F('19.82148') and RESERVED not in data and len(data)==1133,'outside set')
            inventory={**data,RESERVED:None}
        else:
            require(set(data)=={RESERVED},'inside set')
        rule='orbit'
    if engine=='A':
        lib=runpy.run_path(str(BOUND/'glob6.py'))
        g=lib['score'].__globals__
        g.update(T=T,Q=Q,H=H,S=S,C=CAP)
        g['support']=runpy.run_path(str(HERE/'endpoints.py'))['improve'](g['support'])
        margin=runpy.run_path(str(BOUND/'diameter6.py'))['cap'](T,H)
        graphs=lib['graphs']()
        g['T']=level
        if part=='inside':
            require(RESERVED in graphs,'reserved graph A')
        else:
            require(graphs.keys()==inventory.keys(),'graph inventory A')
        flags={key:tuple((r[i]>>j)&1 for i,j in EDGES) for key,r in graphs.items()}
        def score(row,box):
            return lib['score'](row,box)
        unit=1
    else:
        lib=runpy.run_path(str(BOUND/'second6.py'))
        if engine=='F':
            # Use a separate derivative-root proof, falling back to Bernstein.
            factory=runpy.run_path(str(HERE/'fast7.py'))['make_scalar']
            lib['certify'].__globals__['scalar']=factory(lib['scalar'])
        unit=lib['Q']
        require(all((unit*x).denominator==1 for x in (Q,S,H)),'grid')
        margin=lib['endpoint'](T,CAP,H)
        if part=='inside':
            flags={RESERVED:lib['classify'](RESERVED,degree)[2]}
        else:
            flags=lib['verify_inventory'](inventory,degree,T,int(unit*S))
        def score(row,box):
            return lib['certify'](row,box,level,CAP)
    require(margin>0,'diameter')
    print('Graphs',len(data),'diameter margin in billionths',margin*10**9//1,flush=True)
    if rule=='orbit':
        sym=runpy.run_path(str(HERE/('orbit7.py' if engine=='A' else 'orbitB.py')))
    if rule!='plain':
        caplib=runpy.run_path(str(HERE/'edge_caps.py'))
        capT=F('19.821499') if part=='inside' and T>=F('19.821499') else T
        table=caplib['table'](capT,S,BOUND/'diameter6.py')
        if engine!='A':
            runpy.run_path(str(HERE/'verify_edges.py'))['verify'](capT,S,table,BOUND/'second6.py')
        print('Confirmed edge caps',len(table),min(table.values()),max(table.values()),flush=True)
    def initial(key,mask):
        if rule=='plain':
            return tuple((cut,end) if yes else (low,cut) for yes in mask)
        rows=bytes.fromhex(key)
        edges={pair for pair,yes in zip(EDGES,mask,strict=True) if yes}
        box=[]
        for i,j in EDGES:
            if (i,j) not in edges:
                box.append((low,cut))
                continue
            if engine=='A':
                ix=caplib['edgekey'](rows,i,j)
            else:
                inner=set(range(8))-{i,j}
                spoke=[sum(tuple(sorted((v,x))) in edges for x in (i,j)) for v in inner]
                ix=spoke.count(1),spoke.count(2),sum(u in inner and v in inner for u,v in edges)
            # Enlarge the proved cap by 0.01 before using it in either replay.
            h=min(H,F(table[ix]+1,100))
            require(S<h and (unit==1 or (h*unit).denominator==1),'cap grid')
            box.append((cut,h if unit==1 else int(h*unit)))
        return tuple(box)
    low,cut,end=(v if unit==1 else int(v*unit) for v in (Q,S,H))
    n=0
    worst=None
    depth=0
    for key,tree in data.items():
        mask=flags[key]
        root=initial(key,mask)
        group=sym['group'](key) if rule=='orbit' else None
        stack=[('',root,group)]
        while stack:
            word,box,gr=stack.pop()
            r=tree.pop(word)
            require(type(r) is list and all(type(x) is int for x in r),'record')
            if len(r)==2:
                k,x=r
                m=F(x,10**6) if unit==1 else 3*x
                require(0<=k<28 and box[k][0]<m<box[k][1],'invalid split')
                if rule=='orbit':
                    a,b,ga,gb=sym['split'](box,k,m,gr,not mask[k])
                else:
                    a=box[:k]+((box[k][0],m),)+box[k+1:]
                    b=box[:k]+((m,box[k][1]),)+box[k+1:]
                    ga=gb=None
                stack.extend(((word+'a',a,ga),(word+'b',b,gb)))
            else:
                gap=score(r,box)
                if gap<=0 and localize is not None:
                    # Recompute the full alternative bound directly on this box.
                    # A positive result excludes the portion outside the local basin.
                    gap=localize(key,word,tuple(r),box,unit)
                    require(type(gap) is F,'localization requires a rational bound')
                require(gap>0,('failed leaf',key,word,gap*10**9//1))
                if watch is not None:
                    watch(key,word,tuple(r),gap)
                n+=1
                depth=max(depth,len(word))
                if worst is None or gap<worst[0]:
                    worst=(gap,key,word)
                if n%10000==0:print('Verified',n,flush=True)
        require(not tree,'orphan')
    require(n>0,'no leaves')
    if engine=='F':
        print('Bernstein fallback cache',lib['scalar'].cache_info())
    print('PASS','exclusion or localization' if localize else 'exclusion',part or 'global','graphs',len(data),'incident budget',CAP,'test level',-level,'leaves',n,'depth',depth,
          'minimum margin floored in 1e-15 units',worst[0]*10**15//1,'at',worst[1:],flush=True)
    return len(data),n,depth

if __name__=='__main__':
    main(sys.argv[1],Path(sys.argv[2]),*map(F,sys.argv[3:7]),sys.argv[7])
'''

# ============================== frontier/orbit7.py
SOURCES['frontier/orbit7.py'] = r'''"""LJ8 symmetry subdivision for 8-vertex distance graphs. Standard library.

The certificate has binary records [pair_index, split_in_millionths]. Choose the
minimum member on a short pair orbit and the maximum on a long pair orbit.
Both closed children suffice up to relabeling. This is a different convention
from checkpoint 6. Never use these semantics implicitly for historical files.
"""
from functools import lru_cache
from itertools import combinations,permutations,product

V=range(8)
pairs=tuple(combinations(V,2))
number={(i,j):n for n,(i,j) in enumerate(pairs)}
number.update({(j,i):n for n,(i,j) in enumerate(pairs)})


def need(ok):
    if not ok:
        raise ArithmeticError("symmetry subdivision failed")


def group(mask):
    """Use bytes, an iterable of eight integer bitmasks or a hex mask."""
    return _group(bytes.fromhex(mask) if isinstance(mask,str) else bytes(map(int,mask)))


@lru_cache(maxsize=2048)
def _group(rows):
    need(len(rows)==8 and all(not rows[i]>>i&1 for i in V))
    need(all((rows[i]>>j&1)==(rows[j]>>i&1) for i,j in pairs))
    nbr=[{j for j in V if rows[i]>>j&1} for i in V]
    classes={}
    for i in V:
        sig=tuple(sorted((len(nbr[j]),len(nbr[i]&nbr[j])) for j in nbr[i]))
        classes.setdefault(sig,[]).append(i)
    flat=sum(classes.values(),[])
    edges=[(i,j) for i,j in pairs if j in nbr[i]]
    maps=[]
    for block in product(*(permutations(g) for g in classes.values())):
        p=dict(zip(flat,sum(block,())))
        # A bijection that takes every edge to an edge preserves all pairs' colors.
        if all(p[j] in nbr[p[i]] for i,j in edges):
            maps.append(bytes(number[p[i],p[j]] for i,j in pairs))
    need(maps and bytes(range(28)) in maps)
    return tuple(maps)


def orbit(gr,k):
    need(0<=k<28)
    positions={p[k] for p in gr}
    need(k in positions)
    fixed=gr if len(positions)==1 else tuple(p for p in gr if p[k]==k)
    return sorted(positions),fixed


def split(box,k,m,gr,short):
    """Exact checker helper. Return left, right, left_group, right_group."""
    positions,fixed=orbit(gr,k)
    lo,hi=box[k]
    need(lo<m<hi and all(box[i]==box[k] for i in positions))
    left,right=list(box),list(box)
    for i in ([k] if short else positions):
        left[i]=(lo,m)
    for i in (positions if short else [k]):
        right[i]=(m,hi)
    kind=type(box)
    return kind(left),kind(right),(fixed if short else gr),(gr if short else fixed)


def divide(lo,hi,pick,mid,groups,S):
    """Fast generator. Use only proper splits with a common short/long cutoff S.
    First filter lo, hi, pick, mid and groups to the rows to be split.
    Return a,b,child_groups. New lows are vstack([lo,a]), highs vstack([b,hi]).
    Child group order is all left children then all right children.
    """
    need(len(lo)==len(hi)==len(pick)==len(mid)==len(groups))
    a,b=lo.copy(),hi.copy()
    lg,rg=[],[]
    for i,gr in enumerate(groups):
        k,m=int(pick[i]),mid[i]
        positions,fixed=orbit(gr,k)
        l,h=lo[i,k],hi[i,k]
        need(l<m<h and (h<=S or l>=S))
        need(all(lo[i,j]==l and hi[i,j]==h for j in positions))
        short=h<=S
        if short:
            b[i,k]=m
            a[i,positions]=m
            lg.append(fixed)
            rg.append(gr)
        else:
            b[i,positions]=m
            a[i,k]=m
            lg.append(gr)
            rg.append(fixed)
    return a,b,lg+rg
'''

# ============================== frontier/edge_caps.py
SOURCES['frontier/edge_caps.py'] = r'''"""Exact graph-dependent squared-distance caps for the eight-particle LJ proof.
Run python -I -O edge_caps.py T S [diameter6.py].  Parameters are decimal strings.
Call table(T, S, source) once per parameter pair. The returned dict maps
(singles, doubles, inner edges) to a cap in HUNDREDTHS of squared distance.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations,combinations_with_replacement,product
from pathlib import Path
import runpy,sys

def require(ok):
    if not ok:
        raise ArithmeticError("edge cap verification failed")

@cache
def loss(x):
    return (1-x**-3)**2

@cache
def short_profile(lines):
    S=F("2.121")
    @cache
    def p(m):
        return min(a*m+b for a,b in lines[:2])
    stack=[(F(1),F(1),S-1,0)]
    while stack:
        x,y,h,k=stack.pop()
        if loss(x)+loss(y)>=p(x+y+2*h):
            continue
        require(k<20)
        for a,b in product((0,h/2),repeat=2):
            stack.append((x+a,y+b,h/2,k+1))
    return True

R=(1,3,5,7,10,14,20,29,41,55,75,100)
scale=10**9
@cache
def budget_terms(x):
    # Lower bound scaled (2-r)*loss(x/100) for r=j/100.
    y=loss(F(x,100))
    return tuple((200-j)*y*scale//100 for j in R)

@cache
def source_data(source):
    module=runpy.run_path(str(source))
    lines=tuple(module["profile"]())
    require(short_profile(lines))
    require(lines[0][0]>lines[1][0] and
            lines[0][0]*F("2.83")+lines[0][1]==lines[1][0]*F("2.83")+lines[1][1])
    return lines,module["cost"]

@cache
def table(T,S,source):
    T,S=F(T),F(S)
    require(F("1.83")<=S<=F("2.121") and 0<T<28)
    lines0,cost=source_data(source)
    C=7+F("16.5053841681")-T
    ell=loss(S)
    lines=lines0+((F(0),2*ell),)
    degree=min(7,C//ell)
    maxedges=min(28,(28-T)//ell)
    @cache
    def terms(slopes):
        # Sorted weights allow the weakest assignment of m inner edges.
        W=sum(slopes)
        ws=sorted(2*x*y/W if W else F(0) for x,y in combinations(slopes,2))
        values=[]
        for j in R:
            r=F(j,100)
            v=[cost(w,r) for w in ws]
            z=[sum(v)-2*C-r*(28-T-2*C)]
            for w,p in zip(ws,v):
                z.append(z[-1]+w*S+r*ell-p)
            values.append(tuple(t*scale//1 for t in z))
        return list(zip(*values))
    out={}
    for k in range(7):
        for d in range(7-k):
            if k+2*d>2*(degree-1):
                continue
            groups=[((0,1),6-k-d),((1,2,3),k),((4,),d)]
            tests=[]
            for a,b,c in product(*(combinations_with_replacement(i,n) for i,n in groups)):
                t=a+b+c
                s=tuple(sorted(lines[i][0] for i in t))
                tests.append((sum(s)*scale//200,sum(lines[i][1] for i in t)*scale//1,terms(s)))
            for m in range(1+min(15,maxedges-1-k-2*d)):
                def works(x):
                    adjust=budget_terms(x)
                    for f,b,v in tests:
                        if f*x+b+max(c+a for c,a in zip(v[m],adjust))<=0:
                            return False
                    return True
                low,high=int(100*S),800
                require(works(high))
                while high>low+1:
                    mid=(high+low)//2
                    if works(mid):
                        high=mid
                    else:
                        low=mid
                out[k,d,m]=high
    return out

def edgekey(rows,i,j):
    require((rows[i]>>j)&1==1)
    a=rows[i]&~(1<<j)
    b=rows[j]&~(1<<i)
    k=(a^b).bit_count()
    d=(a&b).bit_count()
    m=sum(v.bit_count() for v in rows)//2-1-k-2*d
    return k,d,m

if __name__=="__main__":
    source=Path(sys.argv[3]) if len(sys.argv)>3 else Path("LJ8/bound/diameter6.py")
    data=table(sys.argv[1],sys.argv[2],source)
    for k,d in sorted({(k,d) for k,d,m in data}):
        print(k,d,[v for (a,b,c),v in data.items() if (a,b)==(k,d)])
'''

# ============================== frontier/endpoints.py
SOURCES['frontier/endpoints.py'] = r'''"""Additional exact endpoint test for the tangent checker."""
from functools import lru_cache
def improve(old):
    @lru_cache(120000)
    def lower(lo,hi,k,center,beta,eta,product):
        s,w=100000,20**4
        A,B,E,K=(s+eta)*w,(beta+2*eta)*w,eta*w,k*product**2
        def nonneg(q):
            x,y=q.numerator,q.denominator
            return (-6*A*y**7+3*B*x**3*y**4)*y*s >= 2*K*(x*s-center*y)*x**7
        def convex(q):
            x,y=q.numerator,q.denominator
            return 42*A*y**8 >= 12*B*x**3*y**5+2*K*x**8
        def value(q):
            x,y=q.numerator,q.denominator
            return ((A*y**6-B*y**3*x**3+E*x**6)*(y*s)**2-K*(s*x-center*y)**2*x**6)*10**9//(s*w*x**6*(y*s)**2)
        # q^8 f'' decreases strictly. If f'(lo)>=0 there is no
        # interior minimum. If convex to hi with f'(hi)<0, f decreases.
        if nonneg(lo):
            return min(value(lo),value(hi))
        if convex(hi) and not nonneg(hi):
            return value(hi)
        return old(lo,hi,k,center,beta,eta,product)
    return lower
'''

# ============================== bound/glob6.py
SOURCES['bound/glob6.py'] = r'''"""Replay the conditional eight-particle E* > -20.40 certificate.

Python 3.10+, standard library. Every decision uses exact arithmetic.
See glob6.md for proof and encoding. Approximate Newton and Jacobi steps
only propose rational tangent points and integer eigenvalue bounds.
"""
from fractions import Fraction as F
from functools import lru_cache
import gzip
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
base = runpy.run_path(str(ROOT / "path" / "path_certificate.py"))
require, edges = base["require"], base["EDGES"]
scale, grid = 100000, 10**9
T, S, H, Q = map(F, ("20.40", "2.034", "4.34", ".71"))
C=7+F("16.5053841681")-T
vertices = range(8)


def loss(q):
    return (1 - q**-3)**2


def unique(pairs):
    out=dict(pairs)
    require(len(out)==len(pairs),"duplicate JSON key")
    return out


def preliminaries():
    require(0<Q<1<S<H and loss(Q)>C,'invalid cutoffs')
    delta=runpy.run_path(str(HERE/'diameter6.py'))['cap'](T,H)
    require(4*loss(S)>C and 10*loss(S)>28-T,"degree or count cutoff")
    require(delta>0,'diameter failure')
    return delta


def graphs():
    all_types=base["all_graphs"]()
    require(len(all_types)==12346,"graph census")
    def allowed(g):
        deg=[x.bit_count() for x in g]
        return max(deg)*loss(S)<=C and sum(deg)*loss(S)<=2*(28-T)
    return {bytes(g).hex():g for g in all_types if allowed(g)}


@lru_cache(120000)
def support(lo, hi, k, center, beta, eta, product):
    """Integer lower bound for grid*min(F), exact at every decision.

    With Z = scale*20^4 and m = center/scale, the function is
    Z*F(q) = A*q^-6 - B*q^-3 + E - K*(q-m)^2.
    A Newton iterate proposes a tangent point. Every bound is then
    evaluated with integers, falling back to rational Bernstein bounds.
    """
    s, w = scale, 20**4
    Z, A, B, E, K = s*w, (s+eta)*w, (beta+2*eta)*w, eta*w, k*product**2
    left, ld = lo.numerator, lo.denominator
    right, rd = hi.numerator, hi.denominator

    def value(x, d):
        # Exact floor of grid*F(x/d), after clearing denominators.
        x3, d3 = x**3, d**3
        x6 = x3*x3
        num = (A*d3*d3-B*d3*x3+E*x6)*(d*s)**2-K*(s*x-center*d)**2*x6
        return (grid*num)//(Z*x6*(d*s)**2)

    def convex(x, d):
        return 42*A*d**8 > 12*B*x**3*d**5 + 2*K*x**8

    bound = min(value(left, ld), value(right, rd))
    if not convex(left, ld):
        return bound
    z, bf, kf, mf = .78, B/A, K/A, center/s
    for _ in range(12):
        z3 = z*z*z
        z7 = z3*z3*z
        h = 42-12*bf*z3-2*kf*z7*z
        if h <= 0:
            break
        z = min(1.55, max(.65, z-z*(-6+3*bf*z3-2*kf*(z-mf)*z7)/h))
    d = 10**10
    x = round(z*d)
    if x > 0 and convex(x, d):
        # slope = F'(x/d) = num/den. Minimize its tangent on [lo,hi].
        num = (-6*A*d**7+3*B*d**4*x**3)*d*s-2*K*(x*s-center*d)*x**7
        den = Z*x**7*d*s
        if abs(num)*10**5 <= den:
            p, t = (left, ld) if num >= 0 else (right, rd)
            change = (grid*num*(p*d-t*x))//(den*t*d)
            return min(bound, value(x, d)+change)
    a, b, e, c, m = F(A,Z), F(B,Z), F(E,Z), F(K,Z), F(center,s)
    fallback = base["ratio_floor"]([a,0,0,-b,0,0,e-c*m*m,2*c*m,-c], lo, hi)
    return (grid*fallback)//1



def rank_bound(d, centers, u, tau):
    # d stores 20 times the diagonal of D. R = s J with s = sum(d_i^2).
    s = sum(x*x for x in d)
    R = [[(s if i == j else 0)-d[i]*d[j] for j in vertices] for i in vertices]
    M = [[0]*8 for _ in vertices]
    for z, (i, j) in zip(centers, edges, strict=True):
        M[i][j] = M[j][i] = -d[i]*z*d[j]

    def mul(A, B):
        return [[sum(a*b for a, b in zip(row, col)) for col in zip(*B)] for row in A]

    unit = 2*400*s*s*scale
    ref = mul(mul(R, M), R)
    shift = mul([[400*R[i][j]*(u[j]+tau) for j in vertices] for i in vertices], R)
    shifted = [[ref[i][j]-shift[i][j] for j in vertices] for i in vertices]
    trace = sum(ref[i][j]*(ref[i][j]-2*shift[i][j]) for i, j in
                ((i, j) for i in vertices for j in vertices))
    penalty = s*tau*tau + sum((x*y)**2 for x, y in zip(d, u))
    return (F(2*(trace-base["top_square_upper"](shifted)), unit**2)
            - F(penalty, s*scale**2))


def score(line, box):
    require(len(line) == 55, "leaf length")
    d, centers, u = line[:8], line[8:36], line[36:44]
    tau, k, beta, r = line[44], line[45], line[46], line[47:]
    require(min(d) > 0 and min(r) >= 0 and k > 0 and beta >= scale, "sign")
    costs = sum(support(lo, hi, k, z, beta, r[i]+r[j], d[i]*d[j])
                for (lo, hi), z, (i, j) in zip(box, centers, edges, strict=True))
    return ((F(beta, scale)-1)*T-C*F(sum(r), scale)+F(costs, grid)
            + F(k, scale)*rank_bound(d, centers, u, tau))


def check_tree(tree, graph):
    def walk(key, box):
        line = tree.pop(key)
        require(type(line) is list and all(type(value) is int for value in line), "expected integers")
        if len(line) == 2:
            edge, split = line
            require(0 <= edge < 28, "edge index")
            lo, hi = box[edge]
            mid = F(split, 10**6)
            require(lo < mid < hi, "split outside interval")
            for suffix, bounds in zip("ab", ((lo, mid), (mid, hi))):
                child = box.copy()
                child[edge] = bounds
                yield from walk(key+suffix, child)
        else:
            margin = score(line, box)
            require(margin > 0, f"failed leaf {graph} {key}, score {float(margin)}")
            yield margin, bytes(graph).hex(), key

    initial = [(S, H) if (graph[i] >> j) & 1 else (Q, S) for i, j in edges]
    yield from walk("", initial)
    require(not tree, "unreachable certificate nodes")


def main(filename=HERE/"glob6.json.gz"):
    delta = preliminaries()
    families = graphs()
    trees = json.loads(gzip.decompress(Path(filename).read_bytes()),object_pairs_hook=unique)
    require(families.keys() == trees.keys(), "graph coverage")
    leaves = [row for name, graph in families.items() for row in check_tree(trees[name], graph)]
    require(len(families)==330,"graph count")
    margin, name, suffix = min(leaves)

    print(f"Conditional E8* > -{float(T):.2f} given E7* >= -16.5053841681")
    print(f"{len(families)} graphs, {len(leaves)} leaves, diameter margin {float(delta):.9f}")
    print(f"Smallest certified margin {float(margin):.10g} at {name} / {suffix!r}")


if __name__ == "__main__":
    main(*sys.argv[1:])
'''

# ============================== bound/diameter6.py
SOURCES['bound/diameter6.py'] = r'''"""Diameter bounds from endpoint and total losses. Requires Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from functools import lru_cache

def require(condition):
    if not condition:
        raise ArithmeticError("failed diameter test")

def loss(x):
    return (1-x**-3)**2

@lru_cache(None)
def profile():
    # Lower polyline in the sum of two squared separations. Each
    # segment is encoded by its slope, then its intercept.
    knots = [(F(a),F(b)) for a,b in (("2.83",".693"),("3.15",".806"),("3.80",".910"))]
    start=F(".91")
    for j,(m,b) in enumerate(knots):
        require((m/2)**3>F(7,4))
        for i in range(1000):
            x,y=1+(m/2-1)*i/1000,1+(m/2-1)*(i+1)/1000
            require(loss(x)+loss(m-y)>=b)
            if j==0:
                require(2*(loss(x)-start*y)>=b-start*m)
    lines=[(start, knots[0][1]-start*knots[0][0])]
    for (x,y),(a,b) in zip(knots,knots[1:]):
        slope=(b-y)/(a-x)
        lines.append((slope,y-slope*x))
    lines.append((F(0),knots[-1][1]))
    require(all(t[0]>=u[0] for t,u in zip(lines,lines[1:])))
    return lines

@lru_cache(None)
def cost(w,r):
    # Minimize w*q+r*loss(q), q>0. The derivative increases up to
    # 1 and is nonnegative thereafter. Round both terms downward.
    require(w>=0 and 0<r<=1)
    if w==0:
        return F(0)
    a,b=F(0),F(1)
    for _ in range(18):
        z=(a+b)/2
        if w*z**7+6*r*(z**3-1)<0:
            a=z
        else:
            b=z
    return w*a+r*loss(b)

@lru_cache(None)
def total(slopes,r):
    W=sum(slopes)
    if not W:
        return F(0)
    return sum(cost(2*x*y/W,r) for x,y in combinations(slopes,2))

def cap(T,H):
    require(H>1)
    C=7+F("16.5053841681")-T
    A=2*(C-loss(H))
    L=28-T-loss(H)-A
    margins=[]
    for lines in combinations_with_replacement(profile(),6):
        slopes,intercepts=zip(*lines)
        affine=sum(intercepts)+sum(slopes)*H/2
        margins.append(max(affine+total(slopes,r)-r*L-A for r in map(F,(".03",".05",".07"))))
    require(len(margins)==84)
    return min(margins)

CASES=[("21","3.80"),("20.95","3.83"),("20.90","3.87"),("20.85","3.90"),
       ("20.80","3.94"),("20.75","3.97"),("20.70","4.01"),("20.65","4.06"),
       ("20.60","4.10"),("20.55","4.15"),("20.50","4.21"),("20.45","4.27"),
       ("20.40","4.33"),("20.35","4.41"),("20.30","4.49"),("20.25","4.59"),
       ("20.20","4.70"),("20.15","4.81"),("20.10","4.93"),("20","5.34")]
if __name__=="__main__":
    for T,H in CASES:
        margin=cap(F(T),F(H))
        print(T,H,margin*10**6//1,flush=True)
        require(margin>0)
'''

# ============================== bound/matching.py
SOURCES['bound/matching.py'] = r'''"""Independent replay of the matching bound, using only rational arithmetic.

Run with Python 3.10+ from any directory. See matching.md for analytic steps.
Uses the rational seven-particle energy bound in Li, arXiv:2611.37098v1.
"""
from fractions import Fraction as F
from heapq import heappop, heappush
import json
from math import comb
from pathlib import Path


U = F("-21.93")
CAP = 7 + U + F("16.5053841681")
Q_MIN = F(2, 3)
T = F("2.28")
SLABS = tuple(map(F, ("2.28", "2.5", "2.75", "2.95", "3.1", "3.3", "3.5")))


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def loss(q):
    return (1 - q**-3)**2


def cutoff(budget):
    """Round up the upper solution of loss(q) <= budget on the q >= 1 side."""
    low, high = 10**7, 3 * 10**7
    require(0 <= budget < loss(F(3)), "invalid loss budget")
    while high - low > 1:
        mid = (low + high) // 2
        if loss(F(mid, 10**7)) > budget:
            high = mid
        else:
            low = mid
    return F(high, 10**7)


def bernstein(coeff, a, b):
    """Degree eight coefficients in the Bernstein basis on [a,b]."""
    power = [sum(coeff[j] * comb(j, i) * a**(j-i) for j in range(i, 9))
             * (b-a)**i for i in range(9)]
    return tuple(sum(power[i] * F(comb(k, i), comb(8, i)) for i in range(k+1))
                 for k in range(9))


def halves(row):
    """de Casteljau subdivision at the midpoint."""
    left, right = [row[0]], [row[-1]]
    while len(row) > 1:
        row = tuple((a+b)/2 for a, b in zip(row, row[1:]))
        left.append(row[0])
        right.append(row[-1])
    return tuple(left), tuple(reversed(right))


def ratio_floor(coeff, a, b):
    """Lower bound for P(q)/q^6, within 1/100000 of an attained upper bound."""
    num = bernstein(coeff, a, b)
    den = bernstein([0]*6 + [1, 0, 0], a, b)
    heap = []

    def insert(p, d):
        require(min(d) > 0, "denominator sign")
        ratios = [x/y for x, y in zip(p, d)]
        heappush(heap, (min(ratios), p, d))
        return min(ratios[0], ratios[-1])

    upper = insert(num, den)
    while upper - heap[0][0] > F(1, 100000):
        _, p, d = heappop(heap)
        for num_part, den_part in zip(halves(p), halves(d)):
            upper = min(upper, insert(num_part, den_part))
    return heap[0][0]


def preliminary_checks():
    require(loss(Q_MIN) > CAP, "coarse separation")
    # At most four pairs exceed q0, since those edges form a matching.
    q0 = cutoff(CAP/2)
    require(q0 < T, "matching threshold")
    K, t = F("3.0943"), F("1.55037")
    coeff = [1, 0, 0, -1, 0, 0, -K*t*t, 2*K*t, -K]
    c = ratio_floor(coeff, Q_MIN, q0)
    d = ratio_floor(coeff, Q_MIN, T)
    require(4*K*t*t + 24*c + 4*d > 0, "small diameter")
    # Exclude max(q) >= 3.5 using the other six points and both endpoint rows.
    qmax = SLABS[-1]
    budget = CAP - loss(qmax)
    require(budget < loss(F("1.7")), "large diameter row cap")
    A, B = F("1.055"), F("1.05")
    line = ratio_floor([B, 0, 0, -2*B, 0, 0, A+B, -1, 0], Q_MIN, F("1.7"))
    require(line > 0, "linear majorant")
    require((28+U) < 15*F(".64")**2 and F(".84")**3 * F("1.64") < 1,
            "Jensen estimate")
    require(3*qmax+5*F(".84") > 12*A+2*B*budget, "large diameter")


def spectral(k, x, y, z, m, v, w, tau):
    """Eigenvalues of the reference Gram matrix and the dual shift by class."""
    p, s = 2*k, 8-2*k
    a, b = 8*v+tau, 8*w+tau
    modes = [(m/2, a)]*k + [(x-m/2, a)]*(k-1)
    if s:
        modes.extend([(z/2, b)]*(s-1))
        h = (2*p*s*y - s*(m+(p-2)*x) - p*(s-1)*z)/16
        modes.append((h, (s*a+p*b)/8))
    require(len(modes) == 7, "mode count")
    top = sorted((max(0, g-shift/2) for g, shift in modes), reverse=True)[:3]
    return (2*sum(g*g-g*shift for g, shift in modes) - 2*sum(u*u for u in top)
            - 8*(p*v*v+s*w*w) - tau*tau)


def certificate(k, lo, hi, parameters):
    K, x, y, z, m, v, w, tau, lam, mu, nu = map(F, parameters)
    require(K > 0 and min(mu, nu) >= 0, "multiplier sign")
    s = 8 - 2*k
    value = K*spectral(k, x, y, z, m, v, w, tau) - CAP*(2*k*mu+s*nu)
    q0 = cutoff(CAP/2)
    q1 = cutoff(CAP-loss(T))
    q2 = cutoff(CAP-loss(lo))
    require(1 < q2 <= q1 <= q0 < T, "threshold ordering")
    # (multiplicity, target, sum of row multipliers, lower q, upper q)
    groups = [
        (1, m, 2*mu, lo, hi),
        (k-1, m, 2*mu, T, hi),
        (4*(k-1), x, 2*mu, Q_MIN, q2),
        (2*(k-1)*(k-2), x, 2*mu, Q_MIN, q1),
        (2*s, y, mu+nu, Q_MIN, q2),
        (2*(k-1)*s, y, mu+nu, Q_MIN, q1),
        (s//2, z, 2*nu, Q_MIN, T),
        (s*(s-2)//2, z, 2*nu, Q_MIN, q0),
    ]
    require(sum(g[0] for g in groups) == 28, "pair count")
    for count, center, mass, a, b in groups:
        if count:
            poly = [1+lam+mass, 0, 0, -2-lam-2*mass, 0, 0,
                    mass-K*center**2, 2*K*center, -K]
            value += count * ratio_floor(poly, a, b)
    return value


def main():
    preliminary_checks()
    rows = json.loads(Path(__file__).with_name("multipliers.json").read_text())
    results = []
    for k in range(1, 5):
        for index, (lo, hi) in enumerate(zip(SLABS, SLABS[1:])):
            row = rows[str(k)][index]
            require(all(isinstance(t, str) for t in row), "expected exact strings")
            bound = certificate(k, lo, hi, row)
            results.append(bound)
            print(f"k={k}, slab {index+1}: floor(10^6 * lower) = {bound*10**6//1}")
    require(min(results) > U, "unresolved slab")
    print(f"Verified {len(results)} cases. Conditional conclusion E8* > {U}.")


if __name__ == "__main__":
    main()
'''

# ============================== path/path_certificate.py
SOURCES['path/path_certificate.py'] = r'''"""Exact three-edge path exclusion at diameter <= 1.60, Python 3.10+.

The floating-point rotations only propose upper eigenvalue enclosures.
Every proof decision is replayed with integers or rational arithmetic.
See path_certificate.md. The support data are in rays.json.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from math import hypot, copysign
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
FILTER = runpy.run_path(str(HERE / "row_filter.py"))
ratio_floor = runpy.run_path(str(HERE.parent / "bound" / "matching.py"))["ratio_floor"]
RAYS = json.loads((HERE / "rays.json").read_text(encoding="utf8"))
EDGES = list(combinations(range(8), 2))
SCALE = 100000
DUAL = 4*SCALE
MATRIX = 128*DUAL
LIMITS = (F(2, 3), F("1.55"), F("2.1316"), F("2.56"))


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def canonical(graph):
    """Canonical relabeling by degree, neighbor colors and within-color search."""
    n = len(graph)
    colors = [row.bit_count() for row in graph]
    for _ in range(n):
        labels = []
        for i, row in enumerate(graph):
            neighbors = sorted(colors[j] for j in range(n) if (row >> j) & 1)
            labels.append((colors[i], tuple(neighbors)))
        ids = {label: i for i, label in enumerate(sorted(set(labels)))}
        old = len(set(colors))
        colors = [ids[label] for label in labels]
        if len(ids) == old:
            break
    choices = []
    for color in sorted(set(colors)):
        group = tuple(i for i in range(n) if colors[i] == color)
        # Transposing vertices with identical external neighborhoods changes nothing.
        twins = all((graph[i] | (1 << i) | (1 << j)) ==
                    (graph[j] | (1 << i) | (1 << j)) for i, j in combinations(group, 2))
        choices.append((group,) if twins else permutations(group))
    least = None
    for parts in product(*choices):
        order = sum(parts, ())
        rows = tuple(sum(1 << b for b, j in enumerate(order) if (graph[i] >> j) & 1)
                     for i in order)
        if least is None or rows < least:
            least = rows
    return least


def all_graphs():
    """Augment by a vertex of minimum degree. Every graph has such a vertex."""
    graphs = {(0,)}
    for n in range(1, 8):
        new = set()
        for graph in graphs:
            degrees = [row.bit_count() for row in graph]
            for row in range(1 << n):
                d = row.bit_count()
                if d > min(degrees)+1:
                    continue
                if any(deg + ((row >> j) & 1) < d for j, deg in enumerate(degrees)):
                    continue
                extension = tuple(v | (((row >> j) & 1) << n) for j, v in enumerate(graph))
                new.add(canonical(extension + (row,)))
        graphs = new
    return sorted(graphs)


def paths(graph):
    """All simple paths of length three, counted once up to reversal."""
    neighbors = [[j for j in range(8) if (row >> j) & 1] for row in graph]
    for b, c in EDGES:
        if c not in neighbors[b]:
            continue
        for a in neighbors[b]:
            for d in neighbors[c]:
                if a == c or d == b or a == d:
                    continue
                rows = [0]*8
                for i, j in ((a, b), (b, c), (c, d)):
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
                yield tuple(rows)


@lru_cache(None)
def support(k, center, kind):
    """Lower bound for w(q) - K(q - center)^2 over a complete distance class."""
    K, a = F(k, SCALE), F(center, SCALE)
    require(K > 0, "curvature sign")
    lo, hi = LIMITS[kind:kind+2]
    if kind:
        # On q >= 1.55, w'' <= 0, so the minimum is at an endpoint.
        require(2*lo**3 > 7, "concavity")
        return min(q**-6 - q**-3 - K*(q-a)**2 for q in (lo, hi))
    poly = [1, 0, 0, -1, 0, 0, -K*a*a, 2*K*a, -K]
    return ratio_floor(poly, lo, hi)


def jacobi_proposals(matrix):
    """Approximate the largest three eigenvalues. Accuracy is checked separately."""
    a = [list(map(float, row)) for row in matrix]
    for _ in range(12):
        changed = False
        for i, j in EDGES:
            u = a[i][j]
            if abs(u) < .01:
                continue
            changed = True
            z = (a[j][j]-a[i][i])/(2*u)
            t = copysign(1, z)/(abs(z)+hypot(1, z))
            c = 1/hypot(1, t)
            s = c*t
            a[i][i] -= t*u
            a[j][j] += t*u
            a[i][j] = a[j][i] = 0.
            for h in range(8):
                if h != i and h != j:
                    x, y = a[h][i], a[h][j]
                    a[i][h] = a[h][i] = c*x-s*y
                    a[j][h] = a[h][j] = s*x+c*y
        if not changed:
            break
    return sorted((max(0, int(a[i][i])) for i in range(8)), reverse=True)[:3]


def larger_count(matrix, limit):
    """Inertia of limit*I - matrix via leading principal minors. Retry zero pivots."""
    rows = [[(limit if i == j else 0)-matrix[i][j] for j in range(8)] for i in range(8)]
    previous = 1
    count = 0
    for k in range(8):
        pivot = rows[k][k]
        if pivot == 0:
            return None
        count += (pivot < 0) != (previous < 0)
        for i in range(k+1, 8):
            for j in range(i, 8):
                # Fraction-free elimination. The symmetric upper triangle suffices.
                numerator = pivot*rows[i][j] - rows[k][i]*rows[k][j]
                rows[i][j], remainder = divmod(numerator, previous)
                require(remainder == 0, "nonintegral Bareiss step")
        previous = pivot
    return count


def top_square_upper(matrix):
    total = 0
    for index, hint in enumerate(jacobi_proposals(matrix)):
        for slack in (4, 9, 21, 43, 81, 163, 327, 655, 1311):
            bound = hint + slack
            count = larger_count(matrix, bound)
            if count is not None and count <= index:
                total += bound**2
                break
        else:
            raise ArithmeticError("No verified eigenvalue enclosure")
    return total


def rank_floor(centers, v, tau):
    """Return a lower bound on squared edge residuals via the rank-three dual."""
    matrix = [[0]*8 for _ in range(8)]
    for (i, j), center in zip(EDGES, centers, strict=True):
        matrix[i][j] = matrix[j][i] = 4*center
    rows = list(map(sum, matrix))
    total = sum(rows)
    ref = [[8*(rows[i]+rows[j]) - total - 64*matrix[i][j] for j in range(8)]
           for i in range(8)]
    diag = [val+tau for val in v]
    diag_sum = sum(diag)
    shifted = [[ref[i][j] + 8*(diag[i]+diag[j]) - diag_sum
                - (64*diag[i] if i == j else 0) for j in range(8)] for i in range(8)]
    trace = sum(x*x for row in ref for x in row)
    cross = 128*sum(ref[i][i]*diag[i] for i in range(8))
    penalty = 128**2*(8*tau*tau + sum(x*x for x in v))
    return F(16*(trace-cross-top_square_upper(shifted))-penalty, 8*MATRIX**2)


def lower(graph, degrees, n, long=None, custom=None):
    """Test a common reference, a path-colored reference, or supplied edgewise data."""
    if custom is not None:
        require(len(custom) == 38, "ray length")
        k, centers, v, tau = custom[0], custom[1:29], custom[29:37], custom[37]
        v = [4*x for x in v]
        tau *= 4
    else:
        if long is None:
            k, a, b, t, r = RAYS["graph"][str(n)]
            c, s = b, 0
            ld = [0]*8
        else:
            k, a, b, c, t, r, s = RAYS["path"][str(n)]
            ld = [row.bit_count() for row in long]
        v = [-4*t+r*(4*d-n)+s*(4*l-3) for d, l in zip(degrees, ld)]
        tau = -4*t
        centers = []
        for i, j in EDGES:
            center = b if graph[i] & (1 << j) else a
            if long is not None and long[i] & (1 << j):
                center = c
            centers.append(center)
    if custom is None:
        cost = (28-n)*support(k, a, 0)+(n-3)*support(k, b, 1)+3*support(k, c, 2)
    else:
        cost = sum(support(k, center, ((graph[i] >> j) & 1) + ((long[i] >> j) & 1))
                   for (i, j), center in zip(EDGES, centers, strict=True))
    return cost + F(k, SCALE)*rank_floor(centers, v, tau)


def main():
    for table in RAYS.values():
        require(all(type(x) is int for row in table.values() for x in row), "integer data")
    graphs = all_graphs()
    require(len(graphs) == 12346, "unexpected graph census")
    counts = Counter()
    worst = F(100000)
    for graph in graphs:
        degrees = tuple(row.bit_count() for row in graph)
        n = sum(degrees)//2
        if FILTER["excluded_unmarked"](degrees):
            counts["degree"] += 1
            continue
        placements = list(paths(graph))
        if not placements:
            counts["no path"] += 1
            continue
        first = lower(graph, degrees, n)
        if first > 0:
            counts["graph"] += 1
            worst = min(worst, first)
            continue
        counts["expanded"] += 1
        for long in placements:
            if FILTER["excluded"](degrees, [row.bit_count() for row in long]):
                counts["row"] += 1
                continue
            value = lower(graph, degrees, n, long)
            if value > 0:
                counts["colored"] += 1
            else:
                key = bytes(graph).hex() + "-" + bytes(long).hex()
                value = lower(graph, degrees, n, long, RAYS["final"][key])
                require(value > 0, f"unresolved case {key}")
                counts["edgewise"] += 1
            worst = min(value, worst)
    require(sum(counts[k] for k in ("degree", "no path", "graph", "expanded")) == len(graphs),
            "graph coverage")
    print("Auxiliary graphs:", len(graphs), dict(counts))
    print("Smallest spectral margin, millionths rounded down:", (10**6*worst)//1)
    print("Every stationary LJ8 configuration with long-edge graph P4 has diameter > 1.60.")


if __name__ == "__main__":
    main()
'''

# ============================== path/row_filter.py
SOURCES['path/row_filter.py'] = r'''"""Energy-free virial prefilter for LJ8 with three long edges forming a path.

Arguments are auxiliary degrees (q > 1.55), including long edges (q > 1.46²).
The squared diameter must be at most 2.56. True means rigorously excluded.
The full argument is in row_filter.md. Python 3.10+, standard library only.
"""
from fractions import Fraction as F
from functools import lru_cache


SPLIT = F("1.55")
LONG = F("1.46")**2
LIMIT = F("2.56")
SCALE = 100000
# Tangency points in millionths, indexed by long degree and then medium degree.
GRIDS = {
    F(11, 4): [
        [1073037, 1042062, 1000325, 968825, 954650, 954650, 954388, 954388],
        [1024212, 987462, 959112, 954650, 954388, 945725, 933912],
        [976175, 954650, 949662, 938112, 927088, 917112],
    ],
    F(2): [
        [1114775, 1071725, 1032612, 1002425, 993237, 993237, 992975, 991400],
        [1054925, 1020275, 993237, 993237, 992975, 981687, 970400],
        [1008987, 992975, 984050, 973025, 962787, 953075],
    ],
    F(13, 4): [
        [1050988, 1025787, 983000, 950975, 934437, 934175, 934175, 934175],
        [1007937, 970137, 941000, 934437, 934175, 926825, 915012],
        [958850, 934437, 931550, 919475, 908450, 898212],
    ],
}


def _entry(K, d, l, a_int, limit=LIMIT):
    a = F(a_int, 10**6)
    if not (0 < a < SPLIT < LONG < limit and SPLIT**3 > F(7, 2)
            and 42*a**-8 - 12*a**-5 > 2*K):
        raise ArithmeticError("Invalid tangent")
    b = -6*a**-7 + 3*a**-4 - 2*K*a

    def residual(q):
        return q**-6 - q**-3 - K*q*q - b*q

    short = min(residual(a), residual(SPLIT))
    medium = min(residual(SPLIT), residual(LONG))
    far = min(residual(LONG), residual(limit))
    c = (7-d)*short + (d-l)*medium + l*far
    plain = (c-3*b*b/(2*K))*SCALE**2
    shifted = (16*K*c-16*b*b)*SCALE**2
    return plain//1, shifted//1, -((-abs(b)*SCALE)//1)


def make_tables(limit):
    return [
        {(d, l): _entry(K, d, l, row[d-l], limit)
         for l, row in enumerate(grid) for d in range(l, 8)}
        for K, grid in GRIDS.items()
    ]


TABLES = make_tables(LIMIT)


@lru_cache(None)
def _minimum(table, degrees, ones, twos):
    """Least sum of row costs over remaining assignments of long degrees."""
    if not degrees:
        return 0
    d = degrees[-1]
    choices = []
    if len(degrees) > ones+twos:
        choices.append(0)
    if ones and d >= 1:
        choices.append(1)
    if twos and d >= 2:
        choices.append(2)
    candidates = []
    for l in choices:
        tail = _minimum(table, degrees[:-1], ones-(l == 1), twos-(l == 2))
        if tail is not None:
            candidates.append(TABLES[table][d, l][0] + tail)
    return min(candidates, default=None)


def excluded_unmarked(degrees):
    """True if every placement of the path on these degrees is impossible."""
    degrees = tuple(sorted(map(int, degrees)))
    if len(degrees) != 8 or degrees[0] < 0 or degrees[-1] > 7:
        raise ValueError("Expected eight degrees between zero and seven")
    for index in range(len(TABLES)):
        least = _minimum(index, degrees, 2, 2)
        if least is None or least > 0:
            return True
    return False


@lru_cache(None)
def _known(pairs):
    for table in TABLES:
        total = shift = 0
        for key in pairs:
            _, c, b = table[key]
            total += c
            shift += b
        if total > shift*shift:
            return True
    return False


def excluded(degrees, long_degrees):
    """True if the assigned path degrees and auxiliary degrees are impossible."""
    pairs = tuple(sorted(zip(map(int, degrees), map(int, long_degrees), strict=True)))
    if len(pairs) != 8 or sorted(l for d, l in pairs) != [0, 0, 0, 0, 1, 1, 2, 2]:
        raise ValueError("Expected the eight long degrees of a four-vertex path")
    if any(d < l for d, l in pairs):
        return True
    return _known(pairs)


if __name__ == "__main__":
    from itertools import combinations_with_replacement
    profiles = [d for d in combinations_with_replacement(range(8), 8) if sum(d)%2 == 0]
    print("Sorted even-sum degree lists before graphicality or path checks:", len(profiles))
    print("Excluded lists:", sum(map(excluded_unmarked, profiles)))
'''

# Compressed data (LZMA, base85): tree shapes, ladder hints, stored records, seven-atom tree.
DATA = {}
DATA['n.pivots'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;Cm1+rCk63196q<oQUF1)$ccmO1f45k%VNG2AN%*Kuj8mGL%NMgJ@NT_FITL`%iLe2'
    'f{^<^22LU%QcbIiHkzXN@1s;9HN~)M{I*I)1&miOYB7$h>)i6TNTxiSXgjt|C{jXZWh|BxnrcGgGyrL1Es)W61{e;h>oSZdX'
    '}5Vgj5^rg-V#4iM{%z+hVi7&r`tb^NZ)-5Y=d_BNpbROf<dI15Y*E=~LU$1hr4SVj|^eDw{)!+?%g!-mqM=HR5e0L&noglWD'
    'wk&Cer^osZRRXeTg{r)J5jqM5m|{}JsTm&afSixuA$Iy#XqgW;4x8ecsrlk0JDwoy(<@V?@~C%k5a2g?%P$;U`NYw|XN!E%#'
    ')#9>>M%Y;EZWiK6HWfhTV(sop<`^2b!Jg{77o@+T~JnHr^L@{nDL&nv5U@dq1f(mb?MNE0Mt4_N(^z!J9@Y7eint01v>qt-l'
    'dAetfGm`riD7st;a@2%FODJah#7=C#RkHVeI*gGQE3dcyb9hu8XIIz5c7UV5*w#m)*=+f>oG9fOn<P5jvu<Ag=DNU3qoTsz#'
    '11%DUbZ{=>1E-<??O6?oTNno!;~cjfo1ntIyvn??@p25{6d#0lY*jQ)S2!C1j@wa#0e?WrXmf&UB#k|QAU>F<$YPuJE;Zeg}'
    'wff4i%noROw8+SFut#vGWK$!5v_M<ejuOr#p2|V^HBzb>H<z<KhsA+Lj?Tw@Tu%Iznv$B{#TI-$Nv_$vAvIt;47!R~MD!j5<'
    'uHJP4~P-20Q&ufUK4*1<&Gvz*-mNZ4xRwT#JI0~PNyd@(2X9WK=fG6v0&=UALm2t*~T-PXje`gq#PYAy%?W~<ozmPW1-OkMp'
    'Qb`N~ub<TsHl`ihTGl2K~xqhCTSDt$oK@FIFUny7fLri{BO=d^&4vJ;lp(MQ+M``cVKhn4WrWx)4-pZHx<atm{GJoRxQta_('
    '-l*t+<fR12XZ#!NlKF|}Nd~tRIo7+5xmI%PQ_BJ_><Tn4HhECBl7Ojl5>}<y_hBiwjYIFd6fJi=)Y-ujHaxQi-o8hlAUdI}-'
    '7NV2<+;y{{A_<s0V0amMR?!z>?PYM)>*5~vx*o&xadb4v$mU#%`SimAOAs9;aRg^Q%{<5*BuRe6G!!tee>DrvKb*TJ_NO&()'
    '@OS4@@(??*e3DvDWG1gp<)!6Km&Pk;N>-SlYN?Nn{cde6m+q<Y~%Rdv@pj<OmU#LLW_Nh01HNntfAcJm-Uu1I{wx0X?(HT+-'
    'OHSA7?#Sl)S5f#vhj9%iU!y<GnSRaU$Ks`5Xj$gSjZY!p$n(wQ3ydOLs_!l}eKhXE@#F&~)iE<+at;O$hhsg26W(3Tk5N)Xg'
    'bewF!=jYBPQ#hN6v9f(+?_X@opIQP7Fd;*zc^OP)0KJ=HV{;M<pekXIAAu)hjT=$~VqWtZf%rXrw;sp=PpOF4ZGTyrp9rm{H'
    '2jE3ZDS7j(Mcvf6^Iqx?$Yp9gzm`|75lOm3SAMJXPcSwMr^Zcw<mY6I8@PIC>d?Viv4JlCiUriz57t?^-iys(H)$F`uWq){i'
    '=YV^v6fc%bCM~A(rLG?rItF-0r#V!=tTY^tdWYFyy~VlkgIq~&xQX;UC-2`ZbEi6)8*0rRTu9b8VT|L`1az#UVQ_T*B;_!4e'
    'qO$Y(QcewmiLMV2O^cor4{qW4FU-88=66i#yCFI^N&>BfSCJUNjybLuo<t4gd>qD-)wX!Ce4}L=lMQ=)*0pxCxF-_kUetL{Q'
    'paGR!Cgfk#wZEnBH#hnBW+N@T#XxD26$nCG4cs*netD`w(5@4<K8U6JPM&!$l`Mo?AA8_n1jdj>yO(CQPAIeli#T*jjn`*%<'
    '#sPNqw9Hy&%^fHY*h|r$K*zn3z(BwGhm{F880IT3rgcSiR-J#8C@kMKum8C*>aB%e%-3`<wItgG(@J~fSYyW=?!Pden#(Vc%'
    'R<L<mSKCsi@7dV8Lnv*v%sf;T=>n+4^k?Yb;WKJ6gf3!dXZWDK_-vN_5NS-WP$LwHQTD9#u;!QySWl)^>79%1V31B3C`fUkD'
    '{s9tR5V$t*p~XeR6s;KFHr0&3>~wjVghHMB?4~;yd}RGbz-kH`Swv87+ApE-<SNiFD+qVyFE=GICNm&zeGZC5hZd}HXeX)ah'
    '@01^yP-Ww}iA6_m@Nwc&h<ebrai`iHQh>?Nf6NQoiB?73v5_SirA@(v%+*E4K;HG7ygG>EjpCGSdDV#x1OQKL%J=VfG#N%!L'
    '6%?XU=w9fKarh2U;0wUFSq-T$NlNBFfx&b$)Ps9uSghz2&Q^SL!{_J95$<^82&6BSS<iV3e&E8C%wFjieKfV&W$@>)@w%R9S'
    'aaO`K9Sl~um8CIXHwj?Y_5yxuQq>NVn9pS))6r|s#MA;+}ZZ*s*?Wb0gw}-$emqE~8UrhM{RkOvli{AZGTqh9(Xn<<;Uo1`D'
    'n~O8eGc4^G!bg=?$KH(v<-ng!Q*VP~#27;rb_9~*5ALxvyl+Mjww)ZZ$ur9h?~~!fXb5CLngV1Zkzi%I82j}Fx1Y|9N$mqFJ'
    'Y;h(V-mI=?tb-1dh=wdX<T9LfQK)(gZg}cfYMXfioi2+di*8f#|ISLBMvv3EGTAk^InoV7MxSzADpeaQW~HJ1eB=Z&~~GIGE'
    'YgQ1(_wQyNW%Fs>|e(+d*-nQY{g?B7_@3HE3=hq02FXhUA7FnB17cYMA_4UPDV@Dp`{~B{Yw^NJR-x%GZ$r@TLMC!l4XHOiY'
    'c$eq>><?)ZOX(|&Ksz+{?Bxa3+{$9ew(LirDf!=OQNNVA@TD$8au9ykYhJ7w0cSc}TG!#61sTc_})&vGhlOYqe3%KjZ-_aq7'
    'O^aV|~^coI`R2zR#K5w3)tsF!G8YLY9I+z7G0wYrbl_23UXM$!0&mE)>stEcpego+0?T)gNh2C>yG0x}Lm;K6-o23T2d0{yT'
    '#Ufh8b+o9!{{EES$p)B*M4JY(O0=m6NcQAwm|!3Rcy8~c4bj}YT#V`)_=MwdP&$TfOmef?@g+-m3>ajqS8B`<DTC9s@$2N{H'
    'yj*0`><C-hmH(=n*k(jVBu(7Ln;8P0ofN+`reP}Pk`nGQ1tx6Nbk_6)@Fb2L_cAdz7|X_u_F1?t=p$d-~w9xCf~~N0Q4O!a{'
    '~>R6lkLnhKZMOkYOuHPtj=)zSX}oVwU}?G(=k@RFEtJ49SrwjN-CFKR(=kM_N|@5~cakFgUY$|MZy30uA9XBOoeQC?`3-D9Q'
    'VBTFj>SwFAesu&wl0ZkxXYZ0-*R7^Wk8cEL?;QSdbJ@2mgS`@`q(gSGrSO{)R-nzvw-tb&6E5&9|K<TJKKwMAd6BwuMrfQZ>'
    'cVad}aAY4pygDDdg&xc<RZ%zvq9H(|#22gdr^%!pG>OppukqW8!TRT(JHaJy>N`+_hRPHFge4?%YU{Z^$v*w{8W8IB8wNi7='
    '@3&kfXA`2uf}^?A`&w*ALuwN6=?`P*_|%<_WMk_TkU|>t^`WlAE2tKi6~dwCtv#-_hT%qTfQ#imoK)bjdWnnYaB>DpIqPfcZ'
    'Z8}qR}pzrIQ+y>%j}Sxr(En+{W@OE_FRMzkF%GZ+o1P!jX`4XoLQ?<C*<Dx<QTyHz#?EA`t;M~P7PSh)OPQUyvD7E0`$M%pm'
    'mMq^TG>z@LEYW{%oec=ic}hPym-lF!}dvs;8vCWs8`P`dx^lCKwJ)Y-6?j;4AC#7tZ<T_JL4qI?7pI*wlB1shTV|3^g2zrO^'
    'zO7rtOf2FDLDfw7o*1n}<J{qH2l42bMq<}_M@s#b4UnhYjrnhB$kjWeEJazVn9f_V7A%WO|4h8LScW?N+J%C9|WZDPz(nYa8'
    '48*_%>9`_Q4fUSwZ;|1X3vF)=dX?~2Dj8vpiu4&JPAAF7{o9es2%XbX!_=NfaGb9tR<~%aV_qJ1I(eK`|qA$H;Kl1wLU^m|F'
    'g|jYIY$hJ9*Kg~=YO`5p)qzXEmD3<x_o0SypoHnhUnnRpN&VTBUMgQdq}Qi0O~yK-$UH!kSFK<VRe&Me@eTXdzqg4n#0=hDq'
    '0!+}mOgp&b;czYK5X)a$LvGjEhAcEa$F>DW#D~*YI8i!YahYQ0&CB(8d4>bXYK?v2h-^V1mqJAq1wq-mNp1$^1N&@X~jtJrE'
    'c_+mtz2}BZqAxUd@XHT;B}f008>Kteergt1^5r)|DN|$+1#RDK>F(i$Xo%Btk-<Xd@<ppXJCLA9h^)t{#vsG=>A^{pX#WPsQ'
    ';h0DYM2+ZPk>7tK|(J!*_6>ryJ|feabZ>Z=d+w@VQTTA$7~6=@M{6!@{YudYLNuWae5r%twHl_o4FCaup;t75ZB0OHrvp|>e'
    'O@Z$wFM(IGN;akQ&{(RFbu<m)TXK5$v3>j_*OIupDX9)5KBA)QJEqEAZfCnDMaXkuE<nNI0WIPe>J^}vRfzMJXISCpaNxdds'
    'gsk|7oFhPQvTY2%{r(yMXlcI+D_3pRogYw*G8N)|CCG&(!#w&F{p!n?26^LQ>e5;Y6=10th(-|X=4qmVgfp)(B<yK;SPT}`='
    '#z|6OU&EiA>7?tpN}KP$qI}XTP6cPO+=KT3m;nUkP_v!ifW8cWux7IrM2UwUVqU#{BWqWSb9_y{^$-lq5$pInzcP;`a$=<?q'
    'AIoB+fM{y6`CjS2A`xZ?DR`SbLN&g&f(AEFMf<6G~kIyRtezByxh<XNk+mb@zLsC-9K8kAaRyl9+!2(14lI?Ee;vxx|0IMst'
    'k2-QCEOL;ES-=5>!p-`;Hts}$wE%xR6MITg-;B|R1O#&OA|Z|f{>=l7N~=B-O2CNe>%eTkTeyEaUrv!fDKnU+qr<j<iC|15m'
    'EhfJpPg^Bx6(nJd!Ca@t|jIw*)`n$svf={A&<%sLdYmU484(tGZwL<pi)J9P5Vfk5V<87O9v|F}O&<oO1OeB`-6xsMI;{+OI'
    'HJ<LlFp0lbv+jW#i>GNrhU3NmO~9qFM!w8D|3Vtj6CQ?<W6)0db9xu^YB?eVu2#5yLRIpF1a8#uZ?WMk+APkrMbClpaYFbU^'
    'kSwe635>6HAx|{i3QUBX0tKbGr8&5KR`!bt|BbF_3{)X3Bsl|5dwEbbzm*tmtN1WskN}2{DT1fW<Lh4_6zN#Sg9w5_#9vEU5'
    '}kPog@2*n&u8PFQ&qo8F}M*RK<E!e9$;?(_$k>Q~Yu}b#q&GZl+PzikRA0WSSlJ)&0}GEh)GWL3p88d}*x<EsO8(ezDlVsP>'
    '*?=0Q44k~VwPk5*N<(98d=t0Gj@jWLp_Lnl84b9sb;!D|32;&kiSqU*=*$8TvgXUCmuzYf=qJ7u7m<6c-&M+n-x+TV<pEfS%'
    'K>w-P$^>u!40$E`cR<)U&4;AN2asNQ_%oVK`P7!O|v7nc?kz38YP8Xv-0@L~k04uk`8zHl3b9no`dR%@V3T}0LuBgcBafO{W'
    ')Nq_)=x~x4Y&u;Z#;I0?mQ{%()-7y7F8Uy>xTv%+7h9I*z3kws^$YF>9nCx@v0FLsMn?Mp*VEsYjAGq|vhE|$98^X9(!_WL5'
    '#sbKnLgKi_6SD~veu53VOB?ML8c|%nYupDe7f~A^>s3=mxFC#1bPApj6oK>6O!dH8C}Y%yP?NfRL>D9n5ULgDF%zaoZyN;>y'
    'U3_puVXit&@bN&Pi5L!hd?jhv*2RgD3Mt=wSv`nnYHd?1Go&UI{0YQ*~25z?a7D2vxFHy;b|Ae6s3twkj8&o4^m=v!``FpM9'
    '7~y@>)DBRx2rNb}mbf#XfDAEADX4EZWiQSabr*t!@V0JQlp^-NGr0xdG^#rU>k-6rYG_Nz=unu|*^Vs|6hR1WiWx2`SKJ@?f'
    '9TVS!nDx>2(wa<p{B!O>tNhd3~{T7*d$uhfJqm1X&hYB{BOzX}YvJ`9Y(>$OM%k(E|<1oMf!4x{`EDl!ils>F-WC^uaB9Wah'
    '8G>H(2lZqKH9Gryv&w7qZ0P$h!H`Et7XtW<XiBeyb&E4q7M!Z^%u-G|ds$hL+we7%W)HlyXZ@ssm0vqDuCFArd5mOPZ`Uk&E'
    '+30{o#)Y0ZtDyNt#+kS-3H9Qv})kt-14YIdF=dDeU7Cog`v!W^8_`LDD4Fpt?TxoyrIiVn|M#ax9kuheq^*S(0q{})BVG%B?'
    '->aVb%PIu@SHIyNb0HPOykT5!6wSvC_rvSe6kYIJ@o@AoWg%n|F`)VJ`)U&!Onzx>$E$$SupM`qFiVF$Or&V#b89IBYPMpZM'
    '!mH8`M(5snlSV?vnFV-(_+>}ivBWi@ZU_aucSw0uS(!Y1#rpyxK0a|fuo{)a>#+|!E8Q_{&`!+Lg8JjM^DZN~w2IzuYb6<k#'
    'ogj`DYNJG;wJ_!o3iAp@t7!n3DE-*6O!BYt_tM^edJ^$00+r9kG2(sG}c&=$tE>h@e@3b8|fHUJRL&T}=<H0~F!}_vJ9z~i>'
    'v7{?=10&!bYV{;f@ca!Fm^l8v+;YR>rJ}ydn=oHTA}!^0rPt)3jDA=s4PX4cW9}Bs3Ll5ARaAEH6I<lATG(v4;~T12cnX+_%'
    'w*$k4eJ~M21TYk98b$yd(3+r+D3qm>Y&KJKk{$(`Uf*){!Eo1rFlT)`WD0pT*S><6nKegZaGRB(y~o~$bUbrfGpXutG|a*+3'
    'Zs-nS3?7#v+BtdjuC-5FUq^>%Jg%{=7LFl8QP<cUh!wHX>}Y;U~!j`eWm!avSv*PHH(kL-@J9VYM{t>lVF=2z~aA@=<X<qwG'
    'Y~$-1t5UF-s~1fR}Pghf^qi$YKEW!pYD5#u_bBRJXkMi4SpaO}wi_JqMOUc>9%OkZ1GIn$>FZPM-b3M(*xEm07$?HIj4B}DD'
    'R@N87R#0Wc$S=w}mGh$g7sW>~l<E*d6{;;y3ra~%e%K)^?Q@Qc;M3hf4_?&NRmb2We(r>?v3*SdT6501{Jh<1z=FnYXM^Lj%'
    '%DB4)EmqZTaYyOA(!Zs93W@-8!V;pxI{tB4>dp2uZgfvP1-EDaMOAFIN{i`Dy5Czr)fyczWisGxx6UHWhI$)<-;o)f3)$)=O'
    'USTPUgb}oYS9bhG;)7J1Z>UW8`_+6EP%>vPnEBdy61KR2m}XIMHhd!9k?7Hu2H%V7R?y;j$KX}@o1K5M!I^hafkYrvW%;=8q'
    'er-G_JO6MVCV955m<gJb0cpJF1DtC4Nylrc!j{+_|IxUcd%<+cVwI+zC6V70rD2!-)dEDYKUR`{u_!duOlj9WGJmgpkM_e99'
    '><z$7oAbb7m5dsT^vS}|<2-2dkWsNX~r*!KLmW22y0v*V1J5^|ILGvVPDz9TBRpVn0r7cu-;-F{exlWV~(@4F+=iqJdG^JgR'
    'C+}Z_!#0=C7D-v<XP^yh`pQPAnBlXIAjnZ5_s0!Dx_Z`tQQt(M)Nsq0rj>n0-bFtxNVJlQm%V^J(mV6;}VGq3}1w2?7&!=HK'
    'Y;3lB0Bx0EujO4P@)6<A)}QW1#7<{P$cv}(9)4r%N#5g4K=kjsM2KxgwX)O+I_ZYYY;8xmFKYOc7-^%N!`H<wxTxGgXO`P)z'
    '3Vy&s$@6jPq26BN^$_ax2)TFVW1mPg~C;d@3{tGDZ`J{Rgz|v3&<nnp6rSo51;&7fGK@%R7=`_CBJ<%U5})yq3UQD2Wyt8WB'
    ';yPR2lT;5<69Vne%0mHu=h>S+xJgs_;hUW;dEe108KX0ASHD>2Mj}zos_mPy&*8hJb5*P*~$6HSS~n3GM#|w3T(G=qTz$>$t'
    'bXplmiZc4E&3lL#}v^FHSX6aXC~yy;aVpe$-8fGT`a%Zw<aaoh&7=DZ*nkXeCJEo#<P_lIo|{~DoPMMe*Op~^6blBJxkS!cS'
    'VQrLBI#l4MG))abfkViQxGcD=I4TTwPb!gs*5J*(sw9KqtakHg5z3NNKa$Xi4rE6@P6zH(6{URrVFeSrI)T}DmA*1$f$gDUg'
    'fGEl5RZwy!?+{bu^4JnKc4H`oV|Zhu@V!}k5_Bu+-sH}KMX2v}3sYl(7!uN`VJt=?&l`?`nL!vr&)JFWvA^<bg7YZA0DibfZ'
    'L^d7YWi(y697o=K5g@<{posR<2gSUtwRJg8bX&;yJBsaIEj%3)jNWjJ~-?+`Z3+H?ixzzJ*KL)H?V;~$u=bQd7I4LTLCo~(@'
    '-ZdmEma}4CKjwGNdO_^W%W)8g~bMMNURRnlpSlb;#cLDpYRsY8+Nmnz^MlVLEU*hNm388wR>a296smOXKi#ibE?JBDKGAGF)'
    '4Y7<nH`-1jRJy3I=<w8ZKm7%h&@?AN;dU?C3u#f<j*1)=rU-gCu_u-92{l+*F}Oh`0pREY2sM?)CS>kWnzU=zG~a%ZGH)61;'
    'WxwD_q4P@eU5w1+g#qI0bETo&{VH2x&A1=TS=#JbQLyCDB0S<O>dOgG8W&;ho#*uQw(FqLvHY)in6#d9ded6gjWR*rAbf?ts'
    '077+nnv3XB=*@PAc5r^g3G)Bk9IghZLOcIGwEeCKg5yiCf@=1IQq%kr)_A?K`eoeNO(lM|onC?+0TTp<6RV>)(p%aR2~Ix${'
    '+F$DJSo%_<~^jgxhlci@bnLTqJfH<)~H>Z&|g73=;N|=%xXDPQ;>3oZl1xTaO+jLu3{~Y#>}6Vir4*Df-B2<PaJqZRv>M7t#'
    'X}){40pAYDvE*v{i58_Im0e-bPRE=*<VFtesVpHN@T@JtTHBS)PVQYJ|vyGZ>5>UpWwba>a=X0xfSNA12r*A)kv*L0HmTh*<'
    'W$V)jOw0&LdxH31uG60z%%`1?P(q_le4!c})IRQf+mJIJ;<1++0D=YDUkz}L~+YXe<uZ3`<NQ5}ag^LzHojrV8}zR~i()bfc'
    'ZrM1tG)BEa`-;U^`1~coV)mPa62kB8cU+~#$mX=1lWv6lis*Nd5?*<^-j_o+H*?DZ?^`VqDvci5>iBsGL>AI`ft(Vt0-$UfE'
    'u)UdEaqHyhqjEyUuz`B8F*Y~hG2WH5++U7ILo(-g+Y1lxyc}7Y<6BvVI|uddg_hW_a`=gS?`ca6=OUB@jc{IxB7#8@DOVU1Z'
    '9wqUTp<%#tJ246_0;_G@&#K{x@CO(r32-{ykQdbhs8CsAgjP30jRUZ{rVsjT$U@c(~!Xw#I$gzjujz_V{7XqaR$N<*<I)x8c'
    '!FiwEJM8!BpU)X!5edUL{GWn3R|j*Wdl7agthHu!Ll9)h0OGqB!DAlNnG4mw_&PDRU^0vFUR{^y`FMKonfRU)jFOyM9zFUa9'
    '<S{zk+-z34%cnGTLG6MDg+e*HtdRs-Cmm6fHnNVh8aZ+5lPY|vn`-d#zPU@-ZF5S22@;XKG&M9XhNzHzJ{D=%WP?ZcA+_3)d'
    'Ov30{AwjF~j+sCM%1=h@2k@DuL=jH!Ol^wJ2Ej;s4c>4l(-BlEAE_6eON|5tEJ@qjG2(*=DmI0C2UbJ}l?&u00W-BqJd4vbG'
    'kZd`j8Pwq)PTQ@{8t^uryZ#S&3j<(CrMh!WP8+s=CX-0>2O2b&8Q11clp8<ZTF_34^%Sv<Kb81h^^`LjBWeZz!Z3RseAY9!#'
    'Vqh7$!1+q_hcHIMvx>MPiFt3MHqTRa6<`35RS_NQp_3zFAkXq!K@)XZ!BN{+VSb}Q_D3n3rk;KD9nFFuHl1dNiFhIz@KE@-j'
    ';f9$RRhen>p9TI@h+687&JC%!}KB+1Z0J)?^R_4lM5s6b#bId8E^z*dU&My<^mN!|scj+nj|td?%#EvqG(zs#ic}Q~!79r$%'
    'O~zKNlg9H{ydESVM#T<$@{6w!v&T?lAzQn{`b+vUI;Z%bJFm5pqt{^_$u?3;BcS#}@gaWDyAU}x#XzvEVtSe?irEvY%_7heU'
    '=lWot(9y<hU+ZYIUn@Vcxv%bohM1?g^7~M{(!I)AsVw$g|n@w=j4L8%<m10}-8hhU%tI3|1L8S+MFZ0;OG4x(uU(ntIs)y>6'
    '@3$=zI5~G(%#URtz|YPpL=BD-!{RhXnmZL5sn@G8#wKNkA!sOEl&pI*x(mJSS<LocjsUpgF}FW4k8eI9_zw7T{9X3t8me}fA'
    'Y^zf*SFcsHuaTHx6zc~e#)xRWq>lcST8V`RUVXa$bEgQ|E3)O;t7%2fk|SsJ>zibdN08t9LmY+(zIhh-s)TyDi?zmydn5e8`'
    '@E(!6xWx5oGZa&IaPXDxDgiv#|jpVWaYfHW`aA{EcmIFT7B})5fCd@;7YRlBzN`_gvSw<!bBm+mR~^q-g_Q`e(~G!q-Lm3s0'
    '#MIuUknATHujE-^lGTgb=)CF1-?`f69T8?}4#dMIj2NM^ail|103qjX2e_>01BUEur5sF^)x!luo;PHa8`_fuVMoFU(4?pV4'
    '}SmjyozqI>ZlN5QY03=w#!SjEyqpLnMFN96DSye;CiQf#Ri)8+k4){c-`Hus$_e?v?<EIkFUC%zDuQ<W-I!s;g?8;$vfw(<I'
    '3IfLzIiz~kg@W<-{YVXvy_p(DclJl4dG*sEdPTgm?>R!Y&W-CC(D+3^*Y;PrAsO)@q<`z+N^&K7`h82u`)v~r;^`?<Z7ANxs'
    'O$DUTBjvbe$!|)UX0M(u)kIH^JLR2Enfhtu9nZ35mqAO17+UON%;xYzV?X7z0vjGSuueqwK$F0w>St_rM36`%jP*4<Rg4}V*'
    '{dd)rinX+FgDcUTR~uckgYTZH8W-j2e`u@?Qo71-6cIkN_SJ01rmT9}gyBE6S)8_VSR6|972ZJNp7@)Edf4XE8eM`3MH&wMM'
    'pErBOdj@&9JatXz@D+=!7!##|FCjk%tILcB=ILA(5kA53sj*35PY6P1({rs#?BItl!RP;mO}F_a<6^BoF|b#8^>wGVO{VP~Y'
    'T=q+*qQV5q~pyGl5OoI0AK(Db{$cr>3pGK*x^sgab-rG#!)R&}UVrrWeYu&PHfToPefMYZcs!}H`%8oA|5G_KxFA2OMS53+G'
    '8L*EMB2m^lmBc&Z{5RLk<5X24Cbh8bzu=cgqWKs=BbpN6SF+eC$iAdl#K8UO%YxyY`pv~Pdo!$7K%vbU*o|1;N}KkfU=l60m'
    'MAjZT6ITjgX-TTMaaWZ$kLz+|0p;``im<j*~>2mZw5kv8Ld#}_a)?b)F3t5pctM23Dy5fAV9Y-5^}z#L4SfG+kFGd8w#jLkN'
    'HXIV2LL#z5QIn0S-m#q{Z=LO7_GXhI9&6Ha!GjY=vmp^)};EV(#8g0j0BDCvYt1Iu)@QnjL?!y$kC8r)I@YEbeY<208;>@rl'
    '!dsr5HvXI<^>i!ko%p~OTLr(X+;v0%)m;#U^<@v6=%YUiep^#uy+Y&l}RT361fWyadNvIz6~=c_$ovZvj%@(0{Hx_^Gu^_4u'
    'pa4N&Uz|pSI_(`77(=`Db-AP_-R+q;XtY#fAnvzKgc!}K~O#>1be>@>NF6+tH_pK;rAmLw#u5^xWWK$pg!j+c>tv9d?B^To@'
    'z76lK7*Ev3S;Rn`<SU2L4H&BR{?7j@(UjJp2IlNbBz(ZsE9`>_(B$7)G;r{R+EyN-nZ#zE(_%)3YiX>tulbe8dDpFsYw)hyQ'
    'adnbXi8=qLc{sKYlAb@Su83YM;<!iEK~&_4arp`l6{|ppC)-6kqd_}J9JDywD_S5fQyR4cfNg2OJB|gZ(VAH<qmn`!QI9GbV'
    '~U?S~a=ttV$m%^n!lfyP#YTBkPuzz;rAKJ)7baS@@&VcsmCY$hr*TWt&LO+q`Etkfreq)$;l~qTI>BKsCD~8#ngI|23-`%AW'
    'E70#QfOk_u0kz#vFSKwM_qkR%a*@PJG?8RB)O<>Li^{z}!3C&;^BBq|I;ett0FJCs__FlaF@KVtyGcSh>9s6kbS5QOr&AfTx'
    'B-Qbd9%*&|HZJ->qsOoya`xVDsq>%s|PMYU6k@?&NUw_0L)v6$;&2u=wZ=UisU@vH*>J$IHd5v~yT9$`6i<8yW7%9Aump#DE'
    '3;VtGSa&!$KyLfOCA#(Zx~Vg2AvckhwKL9P80IFbVax|rJNRG>pJ70I0p85`)@do&-cT%^R&0y=aqW-!Fjv;rrHwX^A4CN?l'
    '62s$?nX_phyb8h4IhW63S~J^R>+r~u3!8TL0MC3knK|&FL24>y#q>+n6XE_W)!txpMMq3sJYSH@#HF$<-aLxCA&nC>_6QWyE'
    '$5nHX|~esbxJw^{ujfG(UPEzlBEj9)~BSRM(-pp3tF{)W*$EH+GGBPC$O`@PSD42u$mNCZ>6aT3AbCxJUI(Uvg&3V4L?@g}5'
    'brt%~!9s;!cl;s%0RFRI${F|au=xSVDtpv7wj*<0Gg%{*?jpY=n>j+N6F5cX<66+i7!P7)q5jvkz81h!@oSsw@<S+F)JFh{@'
    '12Y!W8r&-Pc+m^c@wiVdP*F51V>V((0UjX2)yp^3=e_(m7-K=6ok`ize@@}dwFegXt3r!jPW?k{^b4tsZN<YSl4?XVrAzX#Y'
    'ZNVomf8T?p$6MLs>M6SzgR)D;?s8^{T63XUnIqa_T!n=}Cu85PReAPsr+W_G;l@|d?3gt|c1A`6Ej@fN*f+{*LYa2uE{}K%3'
    '3?2(jd+G|_$XmnnQ_Kkh>?;rVhoB6l=>is&bvDahx3>@1n;ic(5v{tp+vW9mVDUv(V`gM*Tx}!1Uy5V1>LnMTvRO7I@L#)AT'
    'VFR*9M%?jTUHLm<ZiRn8vJXht51}<TAP^mf;q(E%T5-#S<9z^&wycmnN$M;_8n0p&mIw&ZLz;0VB2nE~q*8Ku}zZBa2w~JfF'
    't3RjSapijpsxH5{zkYk+@ZWLPaP)|zNkB2$TIV+|mi6P*FPd7EzELaG<iFI~Mi3y^NSX)lYxETgQEQ{E9Zto4Ejp6R#+O(i>'
    'TWUC6#;o@5V|KLwz6q3J|#W#Cj11mJ?23?9d4<9B`sAmC0N$~+jQRS>d35eBm538gfhcAlT4>)wUD**SlFsDW8UG|~vG2_E)'
    'y=mCzjQW_W;Wx`mPMK3Rt#~HBI8D!9fZhbm2|MqIWz}-KZ?rO=0r{FpM@>Vnb(3>uESeMTHE^|dP5Kx9p=k*doMf1LLS6hLj'
    'p${RibCP88}iqKGB^6K84^(tmFzqSAP|G8LcyX50^f!*U~38?kKP^bc^)D=AunKxo6-Xaz0XnWAkxnC*&Kk%AoA@j-4_n<G('
    '`6#Gf`DPjgyx?QKv&uKLLy~8t@RJrX-BD%9J9M>l9=}U1Lq(RC-J7^t9_<nWEF{SRJ=}adHbh?%f+Rbw`6He_wcdv!+sbqjP'
    'z10%!NGj;nqK{537FXXqnzV`4=tUY<v{v&Yv?!uO%QX@I}aQ>GbiZg7n|5z070$#Ry?1EhbCz?iln1Iou>HHZ1ja!g*!cPd`'
    'iv4VxZr8#rs79Zy93*_;#QQB4E!tJcvjZoS^ph(g)4(vJ;&bHora#WeMBB%69(dIw2j);6x2Wv^P9Xlmx&_{n}a+0KIn_cQ9'
    'UBPc;mnW9{OO41sq^%RN*doC)oyk#H5)OYjQDKq;wWPi<M&NMMG2{m;Hwh^Ds*@6Ev3!^5a7qC$PX=7XA@^aJqA2(^t-4i(c'
    '=<Y|`uhn=?@FidA~u3X6Z9F<09UQmM`I`kn<v_IU}N~#<*dkFPp~nG3rOI=5QzC$aM^zl1S`5%`bFLEp1l+;&(sWlR}K$WG?'
    '@47pGt%8z&wr6qko2yi~VH=<}MgNK#Uq&pogik^dh}yi;mhXyX0F6IEB(x%6XOmJ{c#%*l=qq*KiNL&zZo<Z({=$8V87;D<L'
    'G7uhf)5jrL%<g244lrlIX*1~A5gyfMb)ln#zH#H{;l?Z%wc|L;%pHfQ>|`r578POirUPH8b0qUUm>Urrv-Ml{NZZX+Ndpayg'
    '<fL5nDbmqKZYq`=HN@^?eN!G)pX?uDv;<e?o9pj^(()AXDvLtEKmo6~@wah(tK|K342hhda+KK;mrtZ^h*dE=xvB??++OfNr'
    'v6vY)b&4GSAg!CIyF-X_bwKg5N_gcU`j7;D(j79NBE-v+zweee6zRVQ2u1V6a|4mg-{RO|8WzhgL>0j-YfGxMP|tBaTI0bY_'
    'Ot)y@$d<pgaPva)U~_bM$(zJmegva46GTW@xc<hQC*%pSyhFo+tcY+g6Kw>g~)Y8I?}HR<p_`jggIXQ?@bLfX#QmI047U_bu'
    'Z&e_T6sU(WC3jt9#_5T@_PYPm0aXemhm5-r`w=-ho^UI;cLv*lWf!{J!VGLGS2wl4Xsf)ra5pP&lct5pn++JQlaIHlQmotbC'
    '?<R*RDR?MQ!pFY2tud`Apv?9#F2FdB$N`%<pkr=EOXGQ$YXvo<=QoT|zcRD>%SV*9(n!BZy520mOF>P=utQPFyU<gkt?iS+l'
    'U^P>_6+`$&r#9S$DQ-e{3okW0}|1z@_X?5TGnrVMGv)A=C@{xd`r2Alh$R+|^fJ6}bg`7`}^Y{m#tquXLV+UL+0ep3|t^bX!'
    'S?f12m}o_5xX8U$i@QoG-qL3O(=z1V4bs#jo5_=07i68`fv_J;+UCKqU8%yfe3$bw5fHIVVMz<ZfTwZX*H9-b#LrwtXJE;wc'
    '^58Bvb1c0Eks|aQKJXiZHy2b7#$LZ2h>r8+IF7K$P7C0-QfZl6Dx~?+Q58?2I&`}w+s_vYFy?b;^1xEpB*>-3`F?!_mNHC7O'
    '$sjDG7A7dvPZLIQgIc6(rCf>#tJFr>YprypXmsz+-VYQC;7lCfMUcv3k(b3nE#>7u}hsRTx#(b))MS!H4ez?{V}s0j<PSBAF'
    'J0-%Xx?lAa!}n2PjM(LDJCy;)O&6{)8W=hdP09kOXkfn<``@Ae=gA4kbMnq!dl`7kpGP@w2k(U3ql<N!ir>4-3C-pY0Z)BCD'
    ';ZabQP>X@_iy?a_ybh4bBda1S7Yz+et)cl$m%fyx}3h|Vq2dEgtY{?$wc>RF(i&{WxZc{6JNCHy&k~77su#b4Qs%N)g%mNF`'
    'E>V~C!_>o2ToHWQj#Zy%sUpTprZoF{NXO9fU0OEMI_<D90Bs|8vv@0704n!j{yTB#8IIyP=+b*C852IWlN#}+M-?#D;B@Oqz'
    '4|NZ=%2<5j+q{tmZ;aO)-$~Nn7pDTaWzY~=WQpb12*iU46W}9T{X(zrpnU>KFJuFWjqNMLlK1*^vs*iuJPW0i*ILNuj9@cxh'
    'w+1ie&SwM@>I_U2K<-&j2pzlx1ZB4APmWL0-3xV$gWL07}$e-!W}VPkwhtZeO7dg|N5&bM~)6#~aC(3<?=^K`(iC#{PEinZ2'
    'IjhV_{c$Xo=*i2L`7;0wgH1BGJu{_^L{$4{%E`?b-^El`KYV2o(g0zfW2(%+;h44FxxN7Hv1r=Is@A?dDomGms5IQamxP$A*'
    'lUwjBjYd-^~#qFi-8tZ^Y4oV|qO_dWeNnlAR{gZnW?dpd|x<DM8$^oC)^=(6x5YbjGoED-h4xxmohc2qrQC5ePCK-xboB??o'
    '=R9x*<z-mF58==?><O&Cw=gOHY5V*C3TYKSjnr$<;2EOHs?o<@dnsp9S4;;O5G}zT;{1!%Kd-`Uq$&y~@hQu<p8(L9_7Oaar'
    'YA2gEg`#<N$6FR-b=*S`ycH=)m_KCgeCRAS*?Sv=mUl!JA-;~n*eAbT~e5Nx3I!>($*ZXiKqTUu1NnCJ2;i&eCOvI(&K(K_+'
    '13zBbABPI+npZhxx9lp87^N_Z1pH7tg5frG>Wh9YNgRTK13bg+g-xXHkFkMxD2j1%oBmn^iWUEBo>M$@&Q?0c~U4#ShjK9T1'
    'mr)M;~*r_GH5MnN*^VbDr`u#IZ7mruRWsM}u=`fY*M37p&}8Vp$SMiU92yNa=b-&H+EA{OAbS`$qje(^f`OY{>J0ZHs$!73c'
    'ROsKX|7D;d^hNjq{u0t6s00000UPKn2eDHo700F^Yk@f)qH2Dk;vBYQl0ssI200dcD'
)
DATA['n.cuts'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;EFC^R$TyBD84s%Jl14FvtFCrR_eseM5AUMZjf#M)MvW5wc2$I;C)nOWFcuJ4yFJFe'
    'K;0C*El_HlJO_C$tBlngIv1a7^9p~tcFTmc`VuZ@_rj7RDJ^fg|77APZz39;P1lA9JTW;KP(h&N&Ln*ulEo1uB7uJ@F`NQgb'
    '~+HmeTaC)>r+2v=@!hFMW0Z#-`-Umw<}AqXE!5K$dwwALvi$lF&v9Px4k3H}e<yg~Go)+Z7G3TlYPnS_T)f*!Kxq1M-Pl4*1'
    'ShEQq795uf~ym&kt3(M#N6k%zo{L(%@{$9}S`B&+**xOT#qp^s}$7@Qa)acd{U0+x?b7f+3*myl1$)iY*G(GvhRxuRq?LcY|'
    '6Qp|p#<%rXQTia9DdNpNqCUQF18z-v!&tX;wDduI<@M!b`fh^u?W&^BjLho$-DI$nR5*`HF%wPiyQ!N^QEYN0|X_+!^bLL{U'
    'f6_<b9V&*GFW7V5elk7TWXEP^`_8wjs;@bzhB<WY$t@1Z^cbe6ecqRuZn4I=+d@ho$+XKe3;YHFw+P*Dr<XJ2x)7BauUWHs$'
    '6aCbaU<n-YyC!rrcV#qL7Ea9!Dq@R^tpWT>{C+9wU#~Xu9<vEE5oXev&kpzU19X+bSNez?$w{Hnv}o3bL`PJGPD>d3(%y3Ev'
    'OA0Rbm$r;&QB_j|?<fZ<B;ASj6y{Onhmaj}LV|u^v)6A}v@RV#t7s>+Lf@3ryq&xr}2U31>i~ohgLiDaNdo-pn3kT$L|%Szg'
    'W}6HXe}0Onl~Goqlj=r%#(AKX(BZPs_Hgw;8r>`;+@kym|7p<sFF9?|FtgCf@ukiSYq&bN%~q}O4y@X(OfMqvzcD`9??5R2='
    '(<A9jO1n}5VAa)#CnQ|$aLGw#z7qs?(Xwmc2TIhx(S}--qNtq@^iraX)f!9=h*^)4A=xTGrb$^o}>{J|+GvsAtSh^kZ;WReg'
    '!aoA&EFl#1a3<f&K_{8Xm#?*~ER^K*mXE8A4!B$b7Ia}1&FAc*l#A9GN>N76;D?f!wp{aqsM$`1on9?OxQ+y6e<^NO`{VFf!'
    '*UubNLHwjC5VzrON0DzudXD34aV*YI4{`$>W<f<3Q;S|>6Rmb{eAScqLJzKV~(_H7V6GHN68Kj_N*QHtaWnnk(nt4CGDtd31'
    'FyG@P|OTutD|Tg<B>FaJi<oc3q$g_KaKZ?*Cga_ogXM;rm^JC%@!<EUKo)tvFOVDWc^*Sgt&->jiujVFuePG-nHhwSnU;;N?'
    '{Lc-9s<up$!ee!dh=1vu!K!R#@|*=k(ugD*kUnrn0q*y|S{=jZg+U6f6j1=j}`KW+BipIW8Pb#nVYxqg>*;$Z)<P7VFRw&jL'
    '+NJc6UnXKOhVtO>KQ{X>LB1LZ9jd8<?r<nJ9zDE7-Ugj$M<!)M(NG2}ip9gM+K}(2u0=-pUcZKOPw-nld4q66xu9kxN@hbBA'
    '3Al?Vbmx|PV3}ZY4EDWRuPW57q^l{%hQWqPlfZo9DB)p1p@Y{`jYE$;whH0!ZTq~T)RomM5E__!o_ws&bar0os=i656Ap$@L'
    'n(^u8pXXBdg^jA)GU2wlV9L-IpjWe`J@R(_IRx1s!?b@fc=R#jmuk^A)DM80^X%>?~|TcJe7J{s%OJ(otvhxl_`%IxVlagh;'
    'sBC4eFc|U=bxB)v!PANzmqUj?G#7Q9xnGmEE33d%0!Rt0pLrwr$qRTkOpicO6lQC=|UU7u!t?GTAV)!&U#*FAX?9FLzc1Lrn'
    'c_96`EK*8uh5D^&cOL=Y*z!93x)H%s9~mgb@}P^ZmsqU&1IctpEd0yk;2c;DJNO1TLT&DMj7iI%}0Ao+o8II}>eXJ$Q2!G<e'
    '9n7r1XRzi_s4mD7|DoJ0k)zrv%^wL`nU<_D*CYHL<`d+fLuE_T*;ZsY(duHQ)Guo#{51GEgQZm=V-dc_v?&XLC-N_kT7u5dI'
    '$D~GqeQ~IP5yMw_oetMq!Y0j|iiWgo`B*Dpu4I)|v#U(Y3vkx$th5x7%3~!x!^LYd)gN{H+2>1(ny_4>R^~`~U{x3L4CWw3q'
    '-gEe4wsJ{(cM}IfpV-%C8lou*-raNjE-AW@;!f}CSsdc6R>ueK6PFZ<PB2;XoSjGj^CGHLy-_bGu!_@PgNnM$=E$K<`;!NXM'
    'oob$;qOA05GKWCfC_0wt<mlS0#vf^1{DE)zRsj67|!d+dsAABQtRhIE?>N*yDTfP7cX{f;A%b7x`N#27|(JGl)oq%KscGf`1'
    '8_Jr3z_EeF$7yP8Ej{3Djga;O&`yV1;O9H?_e;~bp!eYJGi0_dBzx>1`1vyO4CvhejGAXBUg%B(jX6u{R2I>*RWfm_7l6Zm3'
    '_CM`d4BEijvHqh>Ids_$JqSHZtY!3=Jyg+3rr+9G-@DtaS2WC=jRLIs#j$@9v>vbf@+|E_MqT!bCBYt5p{fWe^z4~>}1PXpb'
    '^Q$?zqSlPmn|lH(EHqu5SFuLUCg;XUmzEXwR{eNIY@ZvJ@@JaEVlk$s2w*gOfSFq~_+TaQeoGuK-}`PFFs3EBYbVIa`2eaKl'
    'R0<2_MQ^|H&}gO+vH`CeN4IdWOMR2{ODPWRt}Ax!H-e}FFiYJckZYOhy2;Sfn^RXbk&`6?h6K7B#UdS78hHpYx2A2p&rp=82'
    'C~u-F&&sDgL={a!8YTlh0*_4o89Hj;A}#!NDaxniaf*KDfB4-*~?a^7RJ&_Y6C`s(Lv8mBe+u2(qZi^nB1E`uA$Y`79aRkbQ'
    '*@b8ib9m3GQ7Zwb04mF4aI3S}w+mF8<@Y*o{2Ynt0zu8;#AzdY|CI1C#8Y|`gUKXNO!e2DcPU(GorlokGf<X>GT_*xBVmolB'
    'TtY3zlCn!n1%17_m97;>3BOe$T`rNT8+TY#XF(8982)vtDgW@$&f-7f2F5hw7iq**9bv|6565M8D$I<!6Nsrygiz8F^;Vh~K'
    'TfhiO02!#A*h~Nifu(d2fEk(4IgV~c*|ytnC{k7thYZhM4Hv<P0fOT{zaL75uW%!iw=VZB#i0?+NF4Ap8*x#u#9?cKp^qhtx'
    'W>tvmYwF_v;)(>536)?{xxT<(PbuqElLIGJ0T;oj}@f|W{>bIt6eJ2*$GNzP`Fx$>6wo<i^oX79aFQ1Cu{DRz1Uj}m^YAZ7V'
    ')W^%UV#XEWGmkwl^a|?D=gi{%_pS)_UW$SKZ*We<GdaVO#q8<bB8j4aqao`gNT&qV%?_NKIrzGhXvCU^&ek%CMeP#JT;RbxA'
    '&^W-RK+F$<&^qSFvaP06#sFY6i?<=EKJi=wMz&WXa~QJy>R3n_(o1y)KLYS-NV{L{@HBi+FwX{UFbXD-7(&kMoFAOb&jw~<N'
    'ii_k3N(y8+3L6s1~81jI;`0U<nE~y$h>g-Ex^^zdBTGUG?y1d4syQ++_6aAaRh_j7<L^4NNzgR$C=P62Xmyr#1;SIqH_*tKI'
    'IS}h=skO?h&*d7to-9Q4!SCro&v>bpkq2FL<0OT2N30Qob<S~7Z?YBi)_xvx-_$V&S*nq@bCk>k!^ZV`UFh=}@+LmNMO(en`'
    '?MgBN^<}8k^|Rpb+ySbmt&g+#}e{Hy|>&cAF$`Sx;}U*qdkaXn?owerDJUX%#dpTjln+Nby7yVi?KQ->1u(1U5PO<%9f8Df$'
    'W!b48gAK$}q!ijL(gSZz<YL_7<ziJo!8kQ|6Lj7nJ&J`09Q=v#dBBOjZmG;r&2`)!u(~O6sPxp}oEatn>;SkgHUcVzRj3*M3'
    '$k%All(?7Nr(!&4oMvfE;k0Oj59fH4PW)nl(>&?65_(T9W<2Qm$>&8^DY@y7OD=?!cJ%kstHqudPanI%(Rqgdt1Dc0=OymV|'
    'Hm(lXWg9nraLZ`{?y7<)I1ZLE&Tf=v=w>GwDAmd|PS8c;4y8<oBp^>XTLZ~fwK7s<;?#^sP56NVwyKs`cHB^u%Mw5tMkH=#X'
    'I|Hq~mamOx;Pt)h<1L-J_2#+{6G$E%k6!PA=O~nIO58e|xfXm-eyH|!T9SP?UiKL=^MDt#6XR)I(I~LRJ#6=g6hQy+`);leZ'
    'g5M$P>O@uRLeKNk-_v~@E`lTB;(XiU<6wr8e~aBV5m3;{zC$!KUTOcI=;4-<7J!2ELpQu$1fO1L{`x@b?loPJz<vvzy|Yv6{'
    '4%)UHCdVSt%m&JgB&q7pHG@+4&iao8&v%5?!(ikkbftU>yJfNk2wKo>GRWY>7_3-gNOktJ$Mm9<vnDe_eUm$Rd!Bhr=0_>-t'
    'Wk@HHO2OPVDw#gs&*o?g)8w3g1696%566p`M$_*PmKE9X)wm7GU~g>PmOUHQ@-<b1n?UV~kX5Ax|yH)6D;uzJX+AbK9nT71q'
    '#Ki?~?tqkT{=fS%%waMWM5niyg?m}PkiZXf==>xVcRnfFKihpQ1IGumzGOK3iu6#5T4M&|j7piamPB8!mU0UQe|LgTJEP^QL'
    '!uEL)$R$06nIqW#FM@iysQJ2g7FjSf*`*$3lEjDI%%+JuVR{(Wv{t5@L;}M&=UdQR3+T(hVHpAo*^s&m1}X__8-XFw!C`xn1'
    'zvZ{bFa#GPCD6-4|7I!Xb{RM>?f9<qMnI?t}r8^`o2b!Bi2)jOxIYuv)`v}!>Hs0SfrgZ*Mg>?3~uN}o8J%}Wg~HSEV{ECdy'
    '+@1Dn%J!Ul(O1JfXN=vzt&t;_cxr4ooc{a<8F8dZLy+8D9;JH#lxUa}{SQw<henbYDZVK8f~LUXlWZiw_f-r(eSRV9TCo`EE'
    'HbAon8p13<WMwG_zAVhoK~&=959K!^7QKgG}z2~|dBp?ge?hg#j$@Btjcd$yspKIBPAe%3VI!crfv)sacXdQzii4YwzXQqnT'
    'MU;e72Er0}BGTViv7E5vdhF4VEaDV3YFG^NV`Q+NUHYLoo400>FqoJiyIN5nMHN2w*#!x}=vJVj38^o`q?xfNQ5O}Drdx0?r'
    'f+MOT9{~52sNQdOJz1fao^i-*L&6OF@P}}T^10yo!h9j7s@QRi>GqG!lL59r6qK&ZT8n;;YAZT-^HXHdEh7Guc>9M@ZA!&tP'
    'ghSi=Mk#xw9EZaWY~%L%x7(=hDgmb25U2i*i@nMVJm*2I>&eMA)DN++WHM(szi4roxW@umz<T*vACH3k~>XQd1i<>%QE|P!j'
    'HC@U~jRA4EMZ{m6fHqcUk3@7MgZp^a0imuA38KJ4W?74A3%`vxb*(=|I;q06nIEnNaG;Bh<GN;L1K(q)DdNSee$srhZya$~b'
    'O?ibtkeIA{Za**QlonJ~p`ZzZYR#9?SE6hSrNh<rBI?o@9zU3A8vJKdkaeEU=Ej2OlB3!ez5upCb;3_5w2(X+EYIV6g6hUn9'
    'L0oFsIEmB=Y72PfE)pfQ%BezUMHicU~OZE3XO)zs<K=DFMeJ{g?+;Hk}vn-hx3;>`cV-MG`+xnQAMla|ZO6$X^O`{!Y)PUUG'
    'mph!!LaSnmY;?K>rCq>jxHf1y)@c}>*O(lWQ4=w4CfTFFO87L?$Em8}G!dlgx(tA?60xCg^KeCl2QZ_vCd&B;q)?<~DYbyi|'
    '96Dk=bCs0IgI3ErE_}FxKeDy+f(rp=(M*_LKnaOUyk0E)fSAW-W@msyk?+F%~<Ir5biPIQ&c2Z4p)N)30?R>TLsua&qKVWMT'
    'R;ABD4s6%dZ6cU4%FstCL{B`DmmcT{vHVzNFoo3m=s9WPx-i^9)8A&>5I69(Wpi>8@@sF(XRZo@)>p%#l-~VW8y9hs%I>Owk'
    'Kq4H%c%`|{qX@>B{)ZIf+Qk(quwvtN0+X)ZveOlmXR3DP@@6#0DABT=sIBLU?U^5+m1_p_6mt0WhWV#7jR_R{sPvil)HGsK`'
    '_o~!E*9Ph09$l+X=)i~*_@t$STz^|)!6Mu4k4p2>xD7^JHo`i`8MN4%8i_IfNe9VWa;8@m^j;k2Cy7aT&w3EIV_|ByiYdBFY'
    '>`V$DMbmrL6ZT62Ye<de^0`Q`F$7SOF%qbO3BGh+235>csw{zAUYl><I959AS1-)mu61O^&)$Cm_w_W5y_p#iiv5nC{S|>E<'
    'sPpH8(s`$dni{Oill{&EwS;oJ)8BBDiDY~J6_e?GJ*p^X>x&gZS>_o0W9jCGw;C<dWLBe(zGM!OsrIIg~cjSz|92`AIQL#r>'
    'RqPP(tK;E!v^P#M2Kp>nX#FGhuCh_+Ps5m{34<X|FNvXs5dhXr5DbFdCQ5T@3?B{DUV)DTJ^C@2pET*sKHfz;v_z1hq08P&K'
    '@_g_)vb0?wHn7sQV=V^lmG^ZHY$6QKi4H;6Ge{vHi6pK<dnM*f7x_Akuuj9gQ07dL5o{&IInm+z@sWs)NxIfp)KPC=_~PS%M'
    'hdeS8%TNJw$DjApNWP(@KTLQh2*EOX!7w`?7e55~XI51nF9vQ`DrNr=CB`ND2EgH!~mKpFak}z^pXPnS}0F`6-)4P>?VirEd'
    '_UR|<&v}`^{-V2J@X%sY2P6n0R|0|#1rQ_Y>RMKvRkwx^&qvZj$y3Zt=yN&#+|oJa0AcHiAQxvB|F0$}u#N<;+i#iNV%RnDb'
    'v3}db4_ZX&Qp+T@L-Uzy#TeVa$-C#Gm~SnQgSNY?{i_a=C_X={E>uU&OlAKf=J^*4gOWzi$ra_rv~Ups03$b_Nv^ijS^BDTl'
    'd&_TPPc+C0lVfg^Q?<!!(pS0&<(zGo|MfYIL5v!WN-l!wO5i^O(5s?0ZTIiWqJmbArS8?aNotnkgOz*vaNwn`bv--`<L7%gw'
    'sw;)ykA0i#3wrSb<$#32#76Uy><0Q#c1W2SUhl`{t?@A=^62tT~u@wz_{Q|gs?$O4gSS0w%{b!tQA(1nxUQ|_AWbCiz%0y!$'
    'oO`m1cfn45#5)G;k{-BD&Nb~J#{6jW!E+H;iq;A6yRq_r@#n^G{i-yHl8Nqo-VEB(|Sg@Nqx2_l<c}~af&v>XZjB=s3LQV2B'
    'cJ9%L9^8lMk4e>qTW8Y(kHLjVkfkYi8`{2<f{5QGQI1s3-hQyAkZJnptEKT+u~}O|<s(76jN=!29=<FF+A;7Gc1-Xy{LQXqi'
    '1Wt6`u|1O5D7X&*YyGg7w*&-GuX5|Xz10A<#o0?(l~jyxRmAex3~Yl%MhP1#@aU;mb+$TB`N!*pgX%PRJr1_4XX9KC7I|-wS'
    'p?dQ0A!D)6GISy_)Y{qrk057_Zax0LCYOBsf8ZcVBEa+3u_KtW4=&V=nI5%x^V8zzLp9iP>eON#|w)RDS+Au<<|}Yn9?%&C}'
    'ka>5z*@-pBfWi&Rn5r3kl4Ibg^LPG>xK)>p8`wKaC;ZrI?$x_z;*o|quc+v!6zqvp9^6oLk9XS}3cC{ply{a>Sqh_;RW9&|t'
    '#2CCpbmWXShO3iqSCjQB&?=J#|NxM2f?M=Ned!XMraEDQS_aV*=pL@I31F61v)5V9@OZ@KS&@F{&c+MY@5#KAoVH5`Jt8`Bt'
    'cfqVV;HHUAugj3y?&b3Qie9{>eV0bMO1Woo*Rd|AZkM+8IC)RPG*byo4)BSOqqNsSND4T|579GXYb2%(YC6bX!B~!?n5vhLc'
    'T9T=d5gFIQ~T<8%P>=r0kmiEbe8qKZWN&U@lLAgU&maS5%;<@4!5cWTiSpNb!UYNsAAMTJ<r*NRc5+e?4sL#pZUPDmrqAW!?'
    '`i43)Bf+(-(q0_#_5O_;!#sUar|6!3ob#`t8!jk|B+P?ufIGt0(Oi0ASzUk;-<2>XhGJb1*<^>{f}73U=wPi2~_Pb*LBZ6Fm'
    '&I{OALR^NdZA{FA(7hRq<qu+ya@@ZY8U>?KklAZx;#y{-D>*(4fL%AYL^#rf70c7^B?!KQ^T$gV1I9Y3i>8ai`_M$EZf>Yix'
    'cCCt&5691Dil;Kig_@iJt^O@tv{w!|Si3GLrvi6(4)O3l_?}Irr9#BUJw3KbQt2_lQ``RX|z%{(Ec7n8X7J;ch@(F!@Imy*E'
    '<C>6EW0%`wUguGctF(<~cFibduxc}-6H@XQ4aJ&FxJ*N}xQkudDQ?E?;l>L!`xGe>5;~VQ_(Zbca)F6-iZ;xK=&IHMmVpgqH'
    'vuhs@9$n|YV6N?`w;5VRM)_uy!iIjCPi0B%y<_3)IJfsTYR}A^>o};noOn-33cOj84i)j(eY`b0pD7pxh*MXkOU^`%XO|(iW'
    '0@7__vX#Hs#;JinlrE&pNXW^H3pMfjSJR=eLVwl5u*-{Ip^n1Db+aw?qwW!b`1;d{9Wv(+nBYD7(S1#$a_y@5z-N^x~?G`~)'
    'fMbW|!lI(9lUY%-asQ-jKPTl_`bFp=jy#m0f)Q@@2fj5QQh>7fppT$U{|Z}pkqX^5jLL(;O#&6FCg3B$!U*5MPc+IHtN)Rfz'
    'BT2RIJzqzBhep3h;IF&8R%8Jh`-=qpQvx|VKhRbnRT-!ClAzk<nT58@m`tz5dRdVDTuFB}#9k)hCo8z@w(aRNgKIROi_)Jl^'
    'BVDBsQnFNGN7%@_5EbzQs@+!MDztJWs7Z3yGI$I*IXYGas5}<W$XKs6Fy!)ZO#2y<#G~4^nA~I>Wf1X6m+M7yXntJ`YU405`'
    '`cvt77AM(?*W@d+1^(^V^I!bTdk?5yiiyn0`B||_@+HRgVNq365G&nwl|XLxf*sn5Wt(<h%eR9vIr~H^C+}*<IH#OF2LgnSr'
    'vu&qU8yqEH4JEaZH<v>h2xI5vUwIQ{0^J@2mKVPfnT7mfUioLiwnldNZZ;%AdCUFnMg}7AX$2W9$0$odOt1CR#4*9f~ObV{A'
    'tWp#guZu>AgoDZa!C7t5hvyqMv;!4k=nj6ZFGF$;_!-m_<xpizaPXK4$ikjr5IMCe2UZ*E7O&_z>2J+{UXUdu74?}b!|sMTA'
    '_$Ta%9X&_>m0Gc*5L(;d;i<{~aQ>ySppaANo7?ToCyc^0#Y_0&bhhTv4s<oTWPoG7&vwGB5v$@Buz%=BPzq?gJ6t3+08|l+p'
    '(eclKr_q|80QiX4!3eQ$;I?6Ue5R1-HBzB#=hUa}>#&+(g<)8(AlR8n??z{0d<E;sGnUE9@;c&HrITujAMI@DN84-YDmNGL<'
    'S0V$B4X*<`E|KP@Mq0;IeF#qZWy6oFKOUYiD1DZZ!=vXlME^x{z@>U2o8sPF6f+LvF0u6>qd*QHFtmB>mup|P{U-c+Qufgu{'
    ')$O)3tjk%%_hyDmU1bKNf_tYX~Ko>#deB2*Y3AFaW_F3lg`UcMH%Wx9K-)S`0<Z<%Ni07S2|r-6c9(#%C(BBV=EZql;#m_hQ'
    '!hU{gKj3|k6AM+<TGVB_a%><XTiF*-8wJ06Z7q0vFlubEG$FQHq)X*$pUl7Mw@U^(9I0yb|%x`XE9Bjm(E%V~`!#6U&<ra>E'
    'Nk!J+*i0;6Ovt&jv|8WuCbDv3fu5DfQCCGe$Cq!IG9O7Sji_A#uG2kp?WtaV*-Ar3Sqh_W8ukQvaX^#vtFiwR(1_+N@X%J2D'
    '+g})ZQq6jixqDrgMX}#w_Q&QK`w~alj{JKaC;ceYi>Lc~>8NZNM#Gzb4Ay)1Szz!$D}~XQyt8LPS!;lF6o#MEGUmShr(*6o_'
    'sS0pn)d~vio?bjP620D3dxtZQKZ=2c!jC1d2X*@qJhZUcI{lIVL#aM6~&7p;2q2o#Lh=~2l=6N*I?0}?fr?E!DjvlB&Bq%vN'
    '~ShAI90$4ynKBY`3Deqw2x5=F^3_LU+q-g$&|PL3av>Y2a|?b8lDqs}tDvyMH=yA6;qkWzb8#M(MCOa#*j!W(WKeS5E<=0bf'
    '2&QR#$AxEP#%CL#fW(V3Rr^9-y;y#E6WlNJ;3)l4JIu3*;U3I6%uUqU)rl4pU=B;?}meXW8U5I0%~291^(q#8SJk?o0G`<?y'
    ')S^kY+aH{>UI@56htXMi*`Z&_<cIHOGH#g^fwg}zjo{q!O8d&_ftq;B^O;+G+O?4u33Lh05O&URIn$Ax4%GhYtP4yH5bO~@_'
    ')|kP}b)5UgbmnOHEuB>HaV?xQ=rAi#42cJGs0|n%uCN-|&8qqu$x|AtunprMGCfZ8gwW4OnaMfJD}!^zIfub``t#2~hwOt0;'
    'Q%2Ze`BDctQ@(e3#PjUV^QY)JbwXm)`fp%0wA*(F(svWJXNqYf_&Nf-QCb9(nZtB)0|ny*I8+_Q~2V-Q!Izei4U8jgT9x=*T'
    '5BR&C*qaR4jQj6RJ<tlMl)%_&e-ahv~ZXn+vP%nZxppKrxnhc*lc_Ep7h5xqlh=Q|@8Z8l(nx(qo8)&gVUZLdCv11GETC3zJ'
    'd;&TP6-bYtyLriMyT-Q_V%g#0#h3~1NGrn}!|d5BJi&795wm|ITyi$KBNvI+7IG^%lT#gjRDB0TX>ukg%<N5|TXFR5@eqnlT'
    '29X4x|_w1%^U#PLKW2oh;&L4C100Oy7dc~Q8^d2||BIa&nw8}<u5}N4}<1B^WEvO(&R?l&}mls19LZ}CbK#oqKogPYy`7)iI'
    '@FAj82IV?cU%Em|Lu8n^=<y^9>W(y09uB*8K$J{oC$-vfQcUJ%n{l0PStqL@>LfqSF_KyLLIRTW|90wc3CCJQpc7U5sMHF-C'
    'dHD21v0}_JF9gkHXoJIaFVU%22aYwSgG{pa9A*_mzVg2l_&i@GU2Gli~T=^H{_9?^ID^7U5oR5+6vRNx#^Ua;4ZYUEGZ&g9$'
    'M%DgWw-1+C2w=8;9>AQ}%eqj<1Ud6EtDMZ9_RZTO0s4Nwj%OS=WQX=;d(i!Rrw@YJev2R>wHbVoa?p?<-?`?d`*X=m_`1Z-#'
    'C?n<ww>Fe=iA9}wKp9E8<`u-2a1g|{91!sS7T@9f-lubAV+2W!^}9NXo7VV$mc!Nxvf;R7nTC!G)zyqs6oHOL4NmtI1zYYe_'
    '=0B+58>csep%Ys=@NQufvzqpA)z>J;gxj8rGS$VNs%wV|6!0MN#g?PG_q?KFsEhDBVM|NJ??t1Oph(+lU2`q3Y5zNX0R*5cc'
    'BT>u}5kYr!fI|JN#@E~m)dZw{DvelcLUCo-#_H9*6^JzH+~~QmFX_!=ZB2s(Dbxtf)h-$sQG;u@jJ`BF&EnFW*fhDu;-epYW'
    'reG9$51&~EX7sgwS(N>q#v=!h1VhB$L{EfMQAk4eYb>8-_tFno{^(t1X8fsv3=i8gtP!cNu-6FU^WDSp#+k7us0OG3^2FJ9;'
    'ts_MGn(zw92?q0}YG;V`1MZjN~PS09J%$+vkM3+ea&)48sjgUJYRk^5a#4U9uzXWP7^EU66G3qiQxxK{m3q#XaQgJbkvX==$'
    'F5IJ-yBoVQ~`xI<ufmy@}!Gjfa<0ivkAv`b~TmxFR?5%dxb)N;-4oEkETVQ&?z0qkOO8HW)n(6Tc7Cm~qb`h$X|cb@mM%W<6'
    'dNw{Y3GJp?K31I!7Kkae@p&C84XKNoPJNh|-Hse&7CKePa5k($L2{z<T9^W}HfjOyj=zf;1b38N?=`(ovZ1uvpMdZM-9Yc*e'
    'p1%dFa88YBKH5BgC_N2vo=kpw`MI;b=QX%=lLpENmHXN>COLWE!kd+L9mZK+uv*8M_}ldH-=bEM7Y-QwCTFD4Bx*zdJgdhIJ'
    '{P95gpho|F!eKJ(a1lm4)S<IR2nar`{r$-WEKNp=5LF7so$x0c*ULA8MX=&H<2Sywia89CG88y$m90b_{$h$g9tIXD~Yzr>G'
    'CPL*Z6rfFSO|h9=y|i<<X{+QT?@J)U^s6Q_Hv19r_E0;b67)hXI!z>W}5*yzYbI3ueEN4x?9+h*NKsb_PYS0eu!4Ywg+rg^|'
    'v6xnh8geB)OLa3e`<M3^%0VE`sFPDXQmE34#{QLtf&H6_CKfpq2Bt51W!h75HFf250&(e>Z2BE|eUQ|x4M`tmM)ABG8Hn*1_'
    'o%t9TKhfXIV%nN!MnlY($Cy4=TeiPCUSJBm}7eYD=;9wZ$h;-5#EXbCKXKIeV$EMz9M6$F5Dd%eLh8*vT&SS5Y`de8bP0e$f'
    '4S5boVI1ue2*V@v{u!F}@~Xcm5#}(Pb%P{IyE6;A;SttM0d2`k8#W3@ud{Qq1q?fJ#W>R{7sPxRBDDD%VSl)`Fdv<H;@W$t3'
    '(`QjZ*x`Z?O}K60}iUQUX(?_+OkHi<kEIgM(_=xeeD5v-JO65fl-pc5?!HBglDf}IJ%Wak#qpN*6knXdsczD9O>&(_p@O}d-'
    'eC0c!1A}FG=s+wRoiF;md!tRalV|lI>)7`*0Zmr%s$RkRrYFTVam_+mW7Z`-;9n3Hldp1>Gg^$Q$%}bBTCF(~&b#ms~(xspB'
    'c}JVMWYKL2n7fM{?eF%pUTK0(!U;xX1Q=3DJVnIIA6ay4f|)pDuZGnnVk=)8=20lBn9OGdR?MclCYx<1^%k1L#){VRr)+kCt'
    '-Ky#<A1I>WhgI!k_`BB}PWdXHvQ(f#Y(1k?8#!TxVYaH)fF7$Udaas_vuFLHj#3`rMQv3>L{t;yzD0Q&@RXzcU(-NPawV(Pc'
    'tt81=lc#?R06P(kEsLtfM9WFeY()~hWpZALB6861vO(!J|8D>#7o+NP>#zHUSR2xi&)?#ahQ-uMRJK&!zNQK<XXlsJ^PdnjW'
    '_?tY?_SJ!x1f!{TfS+OQ!MykT$(Ky7tgTh5mX`i#r0H<CmCkNy1Rc48kk}r6F00g^ZFK8oroux5fdVlLjhcuk}MF0TP$lan<'
    'i5wTzD3*2Wof~6y$McEg~`s+#UK>-7S%Ke%zGzrptDPpb8ZqDwDTOGG9=T=c;L0(`)UK*)Rf|J{64kTS<Hv3l|{39(yx+vl?'
    'ej)-4pd*M=JbTJ{Pnvty}WnNu8OgRHj+M}5F0c2Vf_pIML--bT}d9~int7FJ!#Rb~R0ePxX^@9On4il*0yBDk%%!|dL!VjMl'
    'AIZZHvrJHVu^Y&f<SHIX`+EeWUk%Lbma0giCm*=1TLtT<dr+`x>emf@<tp%Ib-Gp5GNR?$}E&L$TVrWjf^ZdTbl2qp9@kF;v'
    'DW<Hn?l)#ocSDXJ7C>7HY{G=y?GOk|kbwI7lp9(PPhA*9SaR(~?15ew#5j7h_t$ho0-<Nt=EX9PPN`;-?9zdaXxVv(V|DYtB'
    'xN}{4!M<bRBsEDpZ7+qKL>lmDpXKS4B*jXj-E*mu<MWsa5FT1)#zioe@xBd+~yIzXtumG;gjWY_n-E<4CM@&%xus4k9^NzC5'
    'H!$_a4}6UQ|VZ`CDcs(~Y;z`Hn8R?5LfKvdXQh>(E%H0Un*hK)%ir_WbfLNxytH<Z3$Ritm$(28{v>xeY9-1pCUm_8Y5V$;{'
    'lM$d>JSd?2-z^-z3%(sX7x>7yR2A`%T3NE2~A%r;2n%%c42H#k`UOC`F>x>tMSYtvY^hqAy>y<Fi{@Ra7M9lag;z+dKtz5W_'
    'Sv`4z@kCWNKFF|4WFe{h&T=-Mc-ImXVKrCB`g6R{1@XBQ|zUzZ+Ewqccb9gP{=<4Gt03Bs^i)CkQT;&*3a%k(xx3e;!P6;yv'
    'jwtFPRDhqMCglrV(si<vv}L{amWa&{($QklFzs<2kr-OWT)0uaf$kDT1cdw|2CjUsDbmj5dJsNBlc55u@B171dmpi{^SDuRh'
    'UO%eVKR5E#_7%@s=@!H4$O^xBEu;{35uX;h43m>QS+i0M@xntUTjyKAWX3%wEQyLOwrp{VVzM)xF_FlOcJn{nBmGM2zt4&=`'
    '414(7+0AMCjs>C0(b1iVmfXLp6jJcN5u35YgeZ;L!GtWr?(~nUHm^b1Dxhi>p5kvpVEnWQQ#0bwFchsesvOl&TN7yFu0IVI?'
    '=x&ZY#ELLmfM#J=jX4*`4QQ@v!A+w<c)1MU28r~#Hy@IF^4)FargDda-K&zdd7At)b>)V0g&k=~qNMh%IW-9IFYxdtAZC)rS'
    'LHHA-6@&)x4oCoAkjPGg@%R`B$bs$b3#VE8OQt{4%rM<G^_`n=juB5-z^)xRS^cX|-i5jWAG5HAeq0_Lj$<Y1^geF|E2W@VM'
    'tyN1yT<DwWlfj_{CTuIS?1aZ{4g1a0MSfF&s;CwL^n4e;AB0x04qd9A@S?Zq+GqIrl5tsc=<#r^CD#CTRxKwR!3GFJ@_P}Bd'
    'U(n}Kpk3UsGr!{9|fVwGHLWqU3_70kMyp&URy!|=z%HLCO{N<*${R5dn{9k@!W=kVxnjhk{;p9PPMw2{h&qT|7gdR)y{&8Aq'
    'nlaitU|4hf~wF-f<};ylJ&(^r@~bAG0Ys0K8=LxCYex>`)qF9$Z)gX-#>ml5gQ?)(X&nHUJ@^W!nT(#li%P^sl&sD976TKps'
    '7v<{IL)fBTHW^P{DHh<zY&@{8J8RE)oWTH`PdV~#i9^e$<}BCXCM{5ywyGzftMm4J1c(a)9BXF9k@D^*+atKG7*BI^Lx4Yfn'
    '!alZfnCUZT=??M*D1BivRZ{Xw9@j$1uIIwZ-59OIg8wNxUa@bYKoj5Oht3zl~KK)Q6zo8-+)7u$udDhF$=sfLc3v`rYP1eD='
    'NfqjFyBmMoHNMebZXams^YNa!!u4;}C`fQER7F#GDQw6^vnaZ68^11hv5uTBSbAGW_9<6*4a1Xx=uz<4!};RDyVDmgonZ~OP'
    'E_>F@^U!-o!JcUzKAKSw-chO%$s0CAa55Q^5b(}tlY^HF+28oUdM9a^kPt)h3Hlgq+NkR_+aw`4hvKt%CxeibbL7}@<KzpN1'
    'AKNO0nFgSot0Ts)=C1NIVDYWF|;&!<JHkBm(UX5wyW^!nVdFaDJGO1A2M25m_#-Oa2pBC+Yh=Jmv0V`WD;IxbDrHPwgy4Bi9'
    'V+dWB-dbxCwpNk@*hH<()F&QsX1v_RS`*-TlID~g2gwzx@@-Zf96{={JW)RZDGV53`(kk_*KZ)FXJi;gT}@fpqBMk@8Gg}pT'
    'v!R@wjCf=J7NBX$Fr*Z;~nN}OZ7C&T)(pzHs<>BX}G!E?ZAE_FJUp@L?IH8aPtzGUBpQ61jzmgZbRW+$cv2S&q`7K<(_HOsT'
    'vs>7V1#9B*BILh@b}(~W^h5e1Ss_L^$kSM7_i+mX_;}4@Y@j@~s%?l2<~+SoUN&NkX?RHBuj?ql#!7p<+H+zG2$IsJt!x?i4'
    ')UGP8El3A*Gs~i2YWzK4gfR05lIyz#<N?tZYuH!1+J#EjkP8!9YnZ0Ao|$*VUlJ`Zj?bcwSGpxVA_&vsiNS8WSy4fjkc2ILg'
    'qk6x&h>>+~r}1FQzE;>o}f&|Jx(A98mn6S9}V#>6ACK{z2=yI?0w2$9925Qr!Y13)5<RhJSf$4S<-_4f%b<vrFZ>PZ!$5ohX'
    '`4a#-2!d+I{_$PmJj#9WDAIkuGaz%OyAA?jqxK^9vRGzfzr$d<GrC?02w0Zj7#3NcY}L57q;Q$oQUn*Tt&H6}4IncQ^<M2h5'
    'uGWg)Ks>;VYNi2f+;h<5=RkWLfjL-Lt?{gnTZnsrGbZ*qM_#$bj#KFnfKm=yz6W6ZSX#YvoU!%Lw$<9;#9yz6jtUloOQfMbc'
    'ZttFGk1I1KF7Y`Sf!`vAS?p88%wHKBMnu`XkqbN;wI(pTVb+dX%Ci!!8SF=!Nc1rPp!LrwTVP84Pp`pVX*Lk1H1}BnNAa^HQ'
    'QNz4x{CoPZ;ATJO$GRK`FrH5J0mjhrx!UL#8<R{S)L0Uy<}XrTCKi;nZddGfnSQADOMQUWV^@{*G{t?Nx5$qwCdPhq)MNbdj'
    'ce9?>9@5#-nwx0E}dsM(VosG#(rQ@|xWj_9qT!%C6rG3$sbVgg4n0QSUN<)UMPT>b+PzN#I-G1Il~{hJLqrx^kLmHFdJ|zrj'
    '#pWIfKFe3}AE`e7-|hd6)a{+E3%K$;N1<{!Z8UCIO7)N}Uy*>wp$-KZQj&8G-4C0EXxE}O=MUm*){h}5aD2uQjzAe)G>v3Wf'
    'k2>T4ig<cS(cX2K=n%`<T490+aTujbE_bTfp(ERzgz#3=7SjknY9=6rs7~6lK&j?|`*v>Xu=_q1Q0$)?>nqB&-IP1mnhy%gN'
    'EGs;+^D_DNlnk#1%DUd7Mck-J(|%$ip*#!+Q?BrT^{hsT4!eGvpyQ=RM=y46Ux7}MO<Ve}m5yKWZ9<FyrE{=ZriG@{&nVDkJ'
    '%olbO({Le12sqD0B9rcn`Fu}bh=^W^97E6Yeld~d)xt)jA~8K-iUrxbmS)yS)}v9D*YW)3sgFSosZeu*B3!{!Ukvhi6CB~LJ'
    '|s#$CN~BcXuqtb^60UR{%3a_{XzzzER0bt@FK~0AH3$GJuvhsGjJ~_*phm&)Et%3Wp+dBmG<Yx<mhN?NZehAiAB!!uWtoaSk'
    'AEF22NRM3?9g+_mnj$zV3aHIu==5WOkU_ys8AS5L;U`xlE@AESW+W@0$(m5RaJF)65!2b{vvSd0I$?F)$_I|`R?UBvAGksQl'
    'Sk<D4Ur^9i5IKeG?3MC3WIN-=PV{Mf_?3Z5aKnT-VVfa0yWgK3aQ8YkkU<KH%AZa{co>*?ZQ2d--2UGqm?O5(1h)-FbQsu1N'
    '9IBf$A3$(<oT#7AtRtgK6}N(XzUu|l&=JOm!5Ii#K;URb84!sK?MB37HY2iLN4wm$!*xC)IjtcJw_Ln&Xv%gk$>u_eR20eXM'
    'fX!b6>bXOg5I<78}|N8uO5%TJ%gPVZp!nat5-wyQ3-I!^xS%iFEQGGw%~2ouOo>f5}=Zt3#}v9gMs!f#41ogy}02jh}hHKnc'
    'aml`v{i6P0Rns2jV8ON|EPKZL7-wVVe4O8!$yTu%&yS9>@5CBXU!$y<GLfp8t|zep5s+b27d>m%1<3$9+Q^{#%iC*yf)kW|!'
    '3KUaMPg-o$OS{+0mJJU4YY6Z|J9UT~97@bMfxA20ALuim$M<235D)?9OWtM-pR%iieesml8@+kCF3(8sQg<z++%t&ZtG3vS&'
    '$g^T_NB#lM#e3b_dIp*jsv7>$Xpt&RNa#ZVnm-(@7h=*8SK&Cn1XayrSC&mG>iD)YP2*b@>0M4m|AebC#$Xq#db<Q-n#?7a+'
    'hX<$ga^%tZWxF`1Yhle6J~`=XIq~VZcKhD%19M1Lc^c3-dg{lkO0QIl_Rn{lELMHix621%^gL`Yc$vCzUz}}=)FE54I_6xEf'
    'o2d*PJA`7S1`(@x0oQD4K4BgH!37OE;e(HW(P_cMTcf?{O@A{uf+A$cMINf5e9P7ls}j;5)u0xsJj6%xrgvOZbM--+wGvn(g'
    'rDNMMscSGLNXL5Jd|N;_%OE7b&%FO-AFvNt!d0dF%8Tzoe|4@5<I?odZF^##y`of980&Z=QpxLv0^ECmNerf(Qf+wadEk_%Y'
    '3bu&^7fJnmsR$GQk8o{!@u5^|tfXn2M_7j+guBR*ca?#M7W=D<9Z1yl}U{<|P+xl?JY+7hP~83??T-$s(yg%Dh*s#~XXb<r}'
    'u2cIwF<02G<Z{`Z8dYPWU#u5Fze82ac&yUfj3!YkphnwF%7g%3v)OrCpH*bY<<;x`G9$c3tXt@I0){14d+K&S!vG}E)+(V>?'
    '{Yh$TC{zLN-}~^yWAp(yl-SP7oU0W+ZCE5g4+zm1qA@s#0hMtVqQdCjmWLTAP=8elb6SCGWsI|!``F?+>Zk1#(4P>{D;2Xb0'
    'jhgLl87IMOy5u@1>be3C_<HRTwg+h3}zmT)(_|2?^zPJQD4XcyR3I0d<e`A4hpE|e3ZpvOR(1-$zzh`b1>kc2rk6%Fcsbyg#'
    'hnv#kYev9BFwMOoQV%d7bnQ{%HXfJ-#LQR#aVD_OrPbtN-FfAO|qPZ7;ByvW_VK#tj>bX-cz$NP;ok=w%nH@~cNjEqbh0#&C'
    'YdqNeMC1K-=m|DEImS#o)OS(O{ty|-t|#C>}!UCmPDB#SLJ*ISsrFPXBed9UZS3C3@e_O;meJMF#8=*9x%X9>s5BfLCc1f8b'
    '_Vrk=yU(l@K6JDNc8pNCJQdQKwpxyPl!t;GRn2SEJHfW#?SUg<%-66X&LKe>CbpWYiVO-Y>XsV}G`-=K!SY0iLDRKTgR{XfH'
    '$C#f(a2%2zl3M5s9{h0;{R|*~W{m3EV;id+_9SUYuM4ZvHJy%OLWWtVYLM2k)3o-h5dx(kU4z%$r*P29$tfiM0`H{v?JDY1d'
    '67qk->$zTGtl<~2U^;m&=Iu4>#7?%DIif&URR1Y5rV`DJTd!HZ>fweBz(%BEAR+UjeZFnlV>~HGwRn2-mO`uaIG?t4Oei}W('
    '!<koT&uDa*A7S2a$!t+H4!j`cKgrLR{4D&~R+D!LBt~8G0c|5`BI8tV@4<j{YL6iqbw|!2B@GX&l5n^{ECke3?cR?AF0rRH8'
    '`=;y6)N&`<fIF~1QsFHP<@Mdv$kyt;A%&d(YK*sAaYv2ix{1;SSV-P{U+Z|wP)Nd!6~;t^^Wm2Vu;&igk1)|2W^|M!MxD45t'
    'J7v@CzKX_a|UI0Gak4$l9;)4&$M%i`rp*@J6XUviy>%60}i50cdfK_ssu&7`hWaO8W@HR3(7b*-hk;pm+a~EU(fH@`UG<hc!'
    '%dP<4+}f@LiGOsws?km(G-5$`BOHC=izim6F8kmCJ8(&-O*h=9oD&TOy39sbK4ZUY*L-A)LdISUyz~{*NX)M{w~^D)w4FIeU'
    'j4Dnwj+1YYMhNZ!VY$8(Kac>$p=D8sgOf19Xgzsp^(GR<7o;98POH^giX4NMMc>}$$@;WHg_rNn1VU_D(Lj{AVm02p|yzLK-'
    'Md)q;PO{7qcUR1fkWUqcV(QyIYThW<Fl=7bV=nI9g9aieNMeLRBd@Pg1f-l=|*yn4O+dyba&QSiQ}xF)&@yjDgOw!4KfRY%n'
    ';16V-j=r5ka*)rTYaAP$l!^6ip)(m7sTf*-{u(G@OfXURKTRNrKN1grp1_->`#I)Zk;Uc07`D*qp>htOdaLId0!uTIT54VIF'
    'zKxTu}n&LSWR6s{WuG3FR6MQxnKZfMRb@@XB#;n%?Na)Gl9sFcbD|<cYV6CJ;Qb{_u@`FLo6VZT%avsOO{>6R)>r(YfP1j+~'
    'dkf}kUK>%>oJ0b^w}9?|P2lwaruO6L5Ca~p9liCAxna;WhNK??oqfRi74}(X`KR(}eJ??jp?MC!I;NO97yM`hNplT*<?QGmY'
    'bVo!z|M`S-k1os*`UPvRt}9tEgEGy9Jma*#$Gv11fPYUDUbc^wOoQslL>a&<p2FL@6)KtTOG=F@5quzD<RdRGx`8_%Ubspur'
    '7^SS~Oc@S;Sxe&UP+dsJ`7|l%TUTOqeeo2P%Q(z#9oWpJSj+L*&87boT@LPP-5&@FKS^4SHl1(qCCaAehSHL{ocNqP!OEGSr'
    'phwc$sieZ6F{haS{mTO_Ct;X#jy6%@#^ogvW_iFp`h*Sf=@>WJqfy-T$6?o%@A4_kI*gRNX2*2G>QoJj%U6$^R`j@Z_XwUth'
    'ExOQ#OaQxSuG?n~>;_J;jlX@u=aEa=HT<PNv%=@WK$J4Pb&ZXLL*GxWR3(|pZ_*@3#x;sPAm42f*xvZ-QL|e+nk;fz9Op!kr'
    '{1jrEdk*qgRb67wOeO0AqShu<Z}k)ae?Gh+-H7jSpEEX+LnI#%4^Y$3Ud_lD=1>pH=a78XcZ>0vYe5C7W-yt8Hvnj;w&DZd`'
    '}0zWWlVh<^98AC{l8`D@CluZ=;SV_c5!8n21NgC#f#>u><QR*`Hzcr4Oh30pqoFKiql=jn(^n$_Lg46e%Kf;CYHiRD{Ko4;%'
    '}!X2Z>bSm%$>(R(_D+g!BcSw?~mXF3aaPfmm`8txwP|L4IOq8L&UQOL8IRUl{im=5#}7AKlES<ca2UjWo82es&Ka7GnhVDki'
    '3!1SIMD^PUh>GGm%@l#n3U&ijDZN#d6etKyF|#o%&pmFHzXqjqpImL40{DmMf&(TNhDm5e32Qw8YDw;Lx50Fbv}kUK<!tOw_'
    'Qu8A;jqxjaGyi=P$&W0bXt$@cYs3!FTXtChSw7EVd?_KvqnU<!(+E1X*SWo`bJ|6lAulE2`%y=F#s`XMR=3crOq;ed+a2Znc'
    'K8z_6ccaMQcK62n(VQbg-xm7FI(5f6J_6PX1od303<B3hn)ppqFugo~EPsW%8*Vl?#(*EGls93frgh=QiL4T}d0DVk7ILq|i'
    'S6UQjsP#l{BR0F=J?T<H;;M@k(t!dsqJ#*6wLH21wU9IrKTCEHdq3hQ>oCpziW#1p88X+hc>69ch-`73$GHf<jQDMH)3>WIz'
    '=&@S;m_XCt;%^dAILSAZJbc2mvTqJq<Vp!bHBVfo*6u2VG)7sx`6Ct~=c|Xl_n`T$~2yE#SXO4a+?iML6iU)3k>>^NP_(Oj#'
    'm=SYw+SvnddIyJ2x3^HHvZ4ih;@2ZhEioJkL?R@hI@K<YV8jgL*DtN00ahksca2sd}_*D*y9G;MpIjWUXoY4e@)(^5F2DVi9'
    '3!_HA)DdAqr7()IO$$Ph&Qce{VA0u^TkEK(<l-d#up9$(L`KWu>@CWwx6>mv1#1lzLbi0vW#=>RUUs{0ubZYpO2ZXjKFoC#*'
    '4G#rcjCE96&M|t1I8&bWMa6=@3AOgB%ItE&qe{`YjXnLCPzxunbp#x;j44tsX_%2P!`yh3_7C+jsSxrmtK-^TT|fa*cpbZ|J'
    'YfHx(%_sKOr*WQ=<p!r*E4{(9L8E`JxAP?QaDBdJp@k$yoCHQ^JW%I`r48M-z0^-_AMk4LOq;uM;Wel0JR+m{<vo557s2jIz'
    'k+F7wHxs-(MS~<<T1wXbX=JgYkSs#;gmQ1>#YyI?e2nLO+P*s1(ZJ6(0!+nK{+lPK95xCj3oq$`ffC{ft^-Zqf2*qvw4T3s&'
    '8WQHIKbCq(WGiFy;_gj3P41J8n%u+Sk>p7QERYfXhM82>bD{nccuaxkJS{Je%<?edTCeuB9ztCrZ^QoX7^6@3@#PMuqlFkGR'
    'EW!fB;vJTPDnvx#pGtY|!MW&IZ%G%0s!J|7vc1Hw5Jd~?<P)>iyv>Lcd6jYR=D<h?9cjT=NM`Owwj$UqvVR_K1H#@e__2Erc'
    'NUm&)UzB|(QJPr(JwHY~HC&!al9%33?=vqQcp{9$F%o&92FK18o|J=hyR=vVp8(RdeUF|VvX|-`WdXBad3M9&jEdcp2WG`e='
    '`bhtuGzYyQr6v$o%-&{(+P1iv^`}=JafrxW|^am<(v)Fg?#4_6rnR;d|Hz7#{#*9-*%q~RLz7bK&@H-N>c`z@fr9NpX#HWvn'
    '*gR`Lshh^L381Y5M(?SH-&vYMbMtt$v`GEc;K_Y7eHoF-i&OwQ2U%u|io35~g2`I+H=H^sb6Ct?G6eIyq&vSB4GOFHe%drp6'
    'Bt&j+Kl>{r<IOXgT&6c7_x@bfIlQfVulKfF_CSW4Cvv&q*D?1HhO)^M#=@$t&aLfBz3?>(*_V@6=L!W=a~f0v_}@M$NS4DSj'
    'cpn-QGQ$+q_va2V!x*y@j;%!wMy|r$$3sUU@1(gsYquP`=4%$WX0J5Il<2V-V!5dSNEl%Sc7~HIi{-a`%d#e)?0Ty(wEct$V'
    'v&+O)T(9DU6n5kje7g|5SM}A?bP7p_F8THg02LoJ_D?95Ak(;M+)E~3e$LsyJ;`}iSkDZ|b%<Yygj!-{$T)znLZ#Gc=qS6$*'
    'h+s^DkNhQz*JFxCm8g3fJFfxb;Y4M-z<QP0M=t<!`SmwR191G#-kChw<pSawy>77q+(lq^=$0%zC<L=2m|T@tGec(?*sP@G4'
    '^Hp%+9W&62DBW7+m9nX&+|(WG@<^h%AC5YP|Qn2)LERbBXx2pSqNsA$$}>lDqhO1~Q+%SVgbcA33VK<ax=tDm4$`v19*)pNf'
    'ju&WrtC;LjTJmJ;mI&_!!5OY7ZJc(b7!WVRevanV?2JuC`G_|kAf_2HeMBxwTR!<QkCj3Zw{ugVIr;^X;BybnpYZhRVBTk|4'
    'i=y!eb2R0$ey3vL?{+(7ljqbd)fZqql(NdKEJ0a3Q>UAtm;G$a9S;q$#ioxt2di8I+>H}K|&6i!7n1gKd5b)Ae+apfy^=-uH'
    '-)(l!|Ji)N!x{ImB20$@{<`R~u*V=>_AnRWO=cs-<f%77l}0F)o;g<#PfPop_CMg37I~n{O__XM<4s_o82d(m@$1K;Q-Sw|Z'
    '1C0Gl}<py6(>VZ_1tiuyCq@`TMY)VrcXz*QGp<mv`GthUM0~&EcpzVRM1Iqcz1(Q|7=&SuL4$AbA{*{5GFsD?5r*?kUkazI9'
    '2dJ_I`nV3S{ye@9bgH(Ab)PknS3<erM&EH(Y}GAGA%;*?r>3OE|IWfKKHl3fBi2e2=Fg6aJMBS|q2Lv|21lqm??jRAz@4VE)'
    'ep7O=6yMW$X<*Qy8DXcb~C>ONbttsQGdkEju_ZflN9zB6EdP2C@UXd-{3(LN9(6l1k}P_mwZ{ND>d7*AM5+8#Smw88u^xjQ<'
    '*3`m<xYN(Sl`kEmZoX^UAj(MSu?C5mfCK!*|>q!mKJKMr!Ih$FrGg{RQ;{7E1>2equuun&E#9q-ho0jxqSQbhyi~u>te%9i*'
    '9rILFZFQPV*|SzIMXkHyGIgP|^V0Bl<ftrDna^0|KHc3ZcXRdd@2EkzW^g0n68$xDq4b=++1E;zin#m<uXxEDI)+haeE0%Qx'
    '&&1{WCA5J=_awMexGW=JFi#&o)|d-P`{bw2WIi5a_80+Myf_uk<K&Vq2bO=M)uGq5rm*u6Sv7sokUZ3DaE`j7{c^cUbdg4f}'
    'aoRE=|y|CbIdq|7&;_Vs~|82}j1~^yj%QzjO%!<#Jv4O>lX_`<=TK09%$ZOS`2`FjOqT?)DBAg=oNR+eCugGLL&YoRconA>*'
    'DmepPZ=KF`Zg0V+8tq767IFh4jK76ooi&o|<IdSB)Or6{w)7uC$4odbAuq{m$IdS9nINv_)7@&?X78^RhIsKqm!i~gXOGa}|'
    '+)hNzzd?zv!dSBr|7gj!I{AFXBGir{e%j4cA1_X+9U)#7YB~#2hHv+M<(ju@+re~O+3U-&R&58zcD{jCpz35jo*ooUETP!dQ'
    '?PHarfs~2FG7b?HCUFV9sqK+90CfH^aPcyJ%;y!8Tba^!kVy31fvX#8qooMi=QC#7U6Y;Mh;wj76Ap;eZWO2>w8%%#mM?-Bj'
    'Wo~>Bw}~1bA_}&T}DWE$rp-5)*px~q=HPb*!Htrdz3Ns8>xpSbVix3Ndz5tao%L`1Fyt&crq<3i4%F4UU>o=UVXS%e$ODt_r'
    '&-y4B(B@k7l|(%wc|?*e57>D^fhBWWL0fK!P%3gTC=ej~@(Fye&r8jw`A<j+gtd1)GbcwMpsBoL9TC(!d)yyoADl;z{FxwRN'
    'p%tD)|#r$@9ov!An{*BMsv+Dnm}mh<Oy{)Uvt{XVX{7%!HIEUTaZKPFN@A?d~3{3`<b6*h|j6sp`zb)&ZB*67v+4`=hAsJ`n'
    '|GlL2>kIoZq(|z;OziSbx#@%^S^G_kOm3#U3l~7mUd969eiY1C7RTz1c^W@8nmH0e#=?WiY9}~V!J6mj`=z!V5R^gC)*j|#4'
    'r?vKMqh-_qAYE=an{lX?kmU{rlE6__2IyXSs6jZp<FGU;U+Z0^ikAzFS2|=ku$~wuGA^7Et|F%=GNvr_MA$^+2hp%PB4k0~a'
    'Drn!Hdg{kN$F{j8t+nCxx?vSWdIN#BmD~zD|^51pJ}jGPVB2#j5N}<JG<8`vyH>RQU~u0YNTLC>_%vu@)myEpV{@3dRpb=a>'
    'Aa4qgf$TcQmun&a@t}4-Z#|8Nbs6>0v`Y%Djj>XC!^fl*vX<)fB*DwHOtdV~qd^{0#ZdIKQa674CBMKuZZS(mWS}X7s2U%Rl'
    'L<n`VvOD3fZ|?NEWgO|hQt(c_*F+b~3v>@UcANDDJge#<I!U}cRTV<GF8*vyS_{A9d$Pi238*@8f00O2cc)T3GZOIikEVMTU'
    'baLIx@gY#j_2$<A%ZEYi$;P{=eC4r;GGDt^_w1p53ykGw27V|xYaYj@SkYC@oDeyl{g|<RI=bd}yC=}h|Qf#__jy)su>8w=)'
    'dILW?yM`hSFekO3_v8_+_J17{{-px5?WP_ie)|esvXft|`EZI@_8;K;A61?UoA{$(Wuy$K3z{U)e5-yxd0+y_yFok~NNxmFJ'
    '31#gixfyef^?VwOqL}YG4RD#t{-<#INkanuhr{ubXt-68y3S$nvqJ^y!BTZ$;051XK#B4F*HtPyH0hIq}A|Q)t<UTOB0Nd_g'
    'IJWORFuv3ak6nktIr?F|VjVVcJ!d(%u?^*U{~J_d02osQ61kIw<r!d(ueU0E%M;-U64ng4Y-p7PeuT#>?qi@eabb^J&*kZ9z'
    '$#Oe3xUX?vNQKTR%WaYQHCEl;GNM!$##Fta^ARg}K2<9zt~6Wt^Tg6WL0EIE#1OW+==_o@tp;?h3Q&Vyq(4~#|=LT;g$&P|J'
    'XYqv1mD&9%LqF-{_M9V-^EGRivpTh#Ti+LSWN;tUI&oVDxsC4I229vf^27-5@(?@Xb69g!fN;r{7vGk2kZDB^bQX|Z3N0<*1'
    '8~LdbczjE=JJi}X)bh|sUvzXKlr074)$kWnIq$9dlfVKvU;U|0po=se+=J$mrjfUT9=nOIKnU^^YzcINHmD%R==q&CyjP;&i'
    'Bn~dVo@H4tNi~vA=U%KkT$q;I#)Yco67w&O#GsV^0{8Jy|afL2wd;1EC`#Bhpl!iLa$M2x5eVjJLV#PE_3#(2e^DxY8q!<O!'
    '@o$_MtYz8PWkRP%bbhGc8473J$pZmA*ZXj~5_n#Dah9LeZhRiNxcjabduxGt!M@D}FeDB%H}KPV+1N0QWzO+GWzg!u^5jTu@'
    '5xT2~YLXvJpRyxyCeq5Y9&%y9zbk>)a4x;h@GtqiZjp`VRluk~h$6Ejf7R8f%MNAdC@FyF4PT{UQ-5K(3#n1a`qKuJu@@<AV'
    '>7D!Ylv|I66uq6^ok$Haj1tnm}72Y_eAUv^|bWVjd*h!iw=eH|`u{Ynz$Q$Zo4_cB^+Dt?}BUCg>qfYQBLEdmKZ+Visv&8xL'
    'M}4(OmJ*l1a7>lRQH+5N^>@E)xY__`I>9Y$*LjV={@Xc=U{Y9z^Q!#*4i#SZv2#S&PIo^KEUuhPNQ}1t$LfYjed4TFsq`t;r'
    '_@bXHgBm@&>_VASdQNvDiM0Ip5-#C>2MU1uF!qn^D(-&?<^#++k%QNZEHBA7LpI1LIknUC#P?60X}S(D%hSUu9mX5id?<cbi'
    'E2V$RBlq>BAWNl5HU?S(yPPM)zupp1R8x%q-50lhQwmrz4u4=)$;?YDmBECRQXX()^i1NuIEqmK6GJY2AZQWD^7$w<2ko41;'
    'xKcbmY%AF(^!NXZt@t|hBoOja97Gpf8d_apLzU?i}5r&D0UCn{jTP(9p`w((O1<mY+f)WJ}l7@n~hmd?|S47#22&lZ8x&Y7p'
    'S^owac$7-Ecg7b*bMvH{A@pwUG1;9j{;Mg&ox6x(+wkKlwT0Ofh;C-(^G|{T2{83GeD5K8Dx@r7*K}G7G+N0YTD;%I-g3f#v'
    'K)5IMyNn%5#Ut-$vpKhio*QtB)4xaJ3XmO3Bl4nEa3AdRV6qT<{3noRugwfwgi4d72)ddVd(t_qPajMQUDz+hkRp3Wot*kSX'
    'fUv>VO1CT(SNV2@N-OUpM>nYhJ5{iqp=5mB7TWEM7aQ+k^CbpS|j+#;wSE6I0<X~KSe(7@I`<Pm%x8n&|Fn^l!^P^ie=CkPm'
    '{xnTC{=<6yn|I8BfD>4W7Jq;mPIh?kOD0gj5K2kiBCJ*iE~Fm@h+U5KP`3;XuP<5KVXD2Un<Cxz0iW)YY_gCPuup8#*+XD2p'
    'HwTVE$bt-Ra-zR@EH+dUgbLC&43>Sg|i@Uad%CH+>A1JO<i3`i#2@TN94fr2L?q-*jwYp`uBY6^OF19zF6Sz;L4V;T>R^&gl'
    'dv~P2?ddbiE+)K);^4{}to)`!FQSBDtgIj|}AozXiD|Ktctdj~wW*6>>J9}P;By<$U62!%Fr(ko84R370pZ*N&4ZF<uc1R)E'
    'O*Ow)H2bHx0vLT<;yJ8Vn*1_*O5TZIM%0FRy3krh^&}G$!v2<1!FN&8BWm}Xv$8zr=Ia%X^bTd#JurIWI*`hc5$$`!3SY(=v'
    'a@ym*m*##3T3}Q)AJh+UzhJh2VzPo4WosojO?BmUM<1Du1nL)^#ACWd)E>d=wz{Kag<K(0DvPO$D#YAKghy_ZNU-hI2)bkYo'
    '&SwNHP6$^2NOV*QpJNPD$kfX4z%7FBmnYgUo)ugUa2F5PPefEWb=3ZmBy1iy=?qo<d_%e^kA-wxdCnvm#Ug0YMr=+&qaZsZ?'
    '-v?XBF#Uvhr~$|ZY>tb=eA;}0Yg@9vsfP=|r4r`jLAEm8$3{7T9~Xw$a{G-e|H@cL0_egVW`IxU)$7>9+a9xQ=GX7#XDd>iP'
    'Z>`U<y=P|B_C*q(n9uQmB@^)_viuJm&0b=?;_{|WRi{MQ6^ZQ5>2^V!etO^YRp9x6Is@4{^WftS`Zsm}u`E4yA<XPsW6eLD^'
    'p_U);6v>2aCB+T=Y#i!XFQ4kfmqzN}lqkkzdK0CCkgW6%wofRf#bFf8yX`?xRrKfr$;b-1RZ6})U9N>yq~QX;Qe}QP655Az9'
    'g4NoQjgt~f3>1+G36`>p9OR<tIZ_Zm=T0FH9VKBaTQ7+ain_E@pom6dMGATM9;Zo<ko4sf9E>?Kv<d9az)Tb`HtcuVADQfji'
    's@*4+^RY=k$eE!GVqq<0ZKDO7E>dSS8~+=OG8#(1&;gmopuXMqV{^rlspFQPfeWO2_h`nytYI`O~zU6DVqN6FZ@S<xnDMHJS'
    'lra|Mu3bA@5d562^!_SMvx+-auDA|4zE=MoSkCnUrm(yh;8zjxvNd{$-)=Nq+Xox2fpzym#DFUpUN+YJ8uAwQIj%N5+vn2Dl'
    'G%ImhsEHzMotWs(ZyIvHt+V37fWFK4vblK}_S+0tEE;ETb9%3D1HFwVD8CmRYgNOj5zJR@Y&~JjwJ*5P5^ge&>Qeq`j$mCN('
    'Uas?IH2mEmu=l$J2d%UKX97}JU7&0pX>|D(2gL!vyD9+68MK(S!If9E!NG*CD&3fDQP*pXF%e%U<0cxW^NK4M4U<Ac4byZ^t'
    'Ie34(nunN_Y?Dl4)OTfxr6{(LY#uFcv3O&TL`=_ZIO?9gug=*o)r`=jl#TMF3PU>cw1b5nA%wwI_kQ_rlvKUKb3Lf8YK28WC'
    '<A)Rvl><&c^j)vFS;U{k!vZFHBj%fR6C4+I&Sg?pdIhaGVs1*L<rLfyB-imZ+ZPwqhqc$5t<@Q?IYX7N+~FePBlMOL^(d`&D'
    '@CeE$t>+X#itTJ3p50w13G1-p};>8_{vL|X*lWk-?WCDIA@=#gvZh&c&(-j$<R&!15{oFsD__4`AlNUIk{VU@X960o<|E<H_'
    '4*1(xVZG4}8MfEj@r2AWAO6ZXI=`CGJL>zncgfXXj_ZSxt2}M~^@kk$agj+UWLVtzsB8#oTd<}sJ{im~zUM2}SJkS`q->F7U'
    'XoB+#sxl_!y}q1S!fxvn7WuygQGf(X3N_=Ydm6EUMBD8c-0VlgGUQ}WhLOozmupjmK}(IG6d05HFdlPx8)rp5csS|p!^J2EL'
    '{_e89TRM?X%|Fim`O+(s~XKdQsa(}CV0C#QDD;Q4zC#Gni5xOhL?~U95g{_3nzMb<tH}TvhLP~0vz0d%(h!*UO;5oha%+yh3'
    'w!s5Y0a5V2MJ^ZtsdN{#_~{cT^VlUdAj$;Hg&<KKl4P03G3{uKZH=0`>91eclv<#8zurRB+z*vnZ&vMhj@<l6FT1RFaH&+IO'
    'Oz|6vxfqr#x_S1kt94p&O0UpooQq(3(+T(yy!h@cNg>tPZ1(J(BWaz*F7=qT9Wqw8Hj8KW>HfraSJoiD)=h4Ir`@W`!2sziS'
    'KlviNTB4xWAHKb8Kqs|lpoX8UXHudO=JfJq8CV3T>CAt|Tyc)%O=<d?d$jyVBY*8W*-~tsBXzT3@k|B|hx5g53+ruO?!|_qA'
    ')5Wl~poVNZNG`I=C`pr?osVs6ya}5aYD9xm<s_?0vpV;33+gw!#0QkkJ@B%e+lnn1aLv^aqLP>6X*PsS?2)KNK4nNwOjy%*N'
    '8Be1hucKZJuoskqWf`*54;9C50OtoSS5DKpt%vjzU29mh+__}eqbx8aJ%ifD=D7p(L?ct$IEU7Ycw0SwZ#uCNY16!XMMb;G{'
    'g3TWkzJ>gK{cj#g!!Zc)_H6_KeeWMC&bI;cfcJRn0jH2jwEY=>{4L2Nr;%!C7Q;=069@MX-(<<GEEW^W7~iPWQ!`NG+f6+pI'
    'NApe$Ze9Fflm=JHjHt|Fddk<N~}e1HdC$bQLktveSPt3)lrHs+MuW(}@*HPjk0L`rk|#xbD3-SOd{ZoW?}(E!>_VUS;(2!yI'
    'bU;o09YzW*`({DWaF;8*07&DOlZsbXE3efX3XCjN@FOqC0rq;zaJ|n?N>V}>~6yt_cTVEX(3LM==Ao3t5Cad5<q{>y2Jt;Os'
    '&PW2j$twH52{`@NAPG*eViK^j+7Pzb1kQ@QKYDYqc-X69X@H@&=JJ`=j-Vm0AsqziJS0Uz!d7hy>8=zcaWbosBWe{JT>N+Pl'
    '}s2L{{f!Y-g9>+?z&zhW~>^E9O-`7<M@PM$Tuqli0XcRp83LV+d9nLcMMG_fek^cG;A@o_VwT9d_3xK`6V4<1LLV}9Kl9(*`'
    'Umm5O5e%kSH2t>3RDbZgnb*;rlaq2uD59t1cZ;_0TbFrkPYZF2fI({*4Wg>VaAyMh;sTmcb~d=-7M9q{;^+JW;=Nk(+cNW|^'
    'hP&v=^5*Y_FKFetvyV~Mq@$d+8+s&V_AUimM=ahCku9A=%7CniB%J}$>zWs0#tN-g2yq&+AWQtxty*;9n)z=tY{>~YH)A^tz'
    '3JJ`;Bhek-N8lBY0vsWB`+8AZYWUx@qynk#?mJK4;SMRlrMEcV?$e#6s`O0Pu#QCOq8dBC+tckEpn4jz;bSJ=Y(VaEnGLbyU'
    'O~!*Xs=#LeY)M&wf?ey$V<NDg9~U=EgQ!LA@;dUZA!;*Y`evP|1kVi?-8coQp!T|siE;?08{HHP)D23#UY0DBZ2kGSf*64~!'
    'cT%Q#wbQxdGqe8Kbv=-MBMJCE~y8g@!^6rbXQ(?y9`i8w~43-^KjwjMQX6>4ZO!ktn5A1v$*+wrrEo|CH55<mVssF^v+!-eh'
    '$zQ5Av4*Mhf1=75r0kT_&GpX-M0*pspN@T?xI(SOWEK;K+BKGAbPdOG>6qntT_*Tm^P;w@WluGx8qy<Ne1#(}fVJVNZCEhSH'
    'PbfusxIqkI?vSQ<KH*x-8>YE){~>N$f`h=9GU0(4gzaujZ{+WCO$5xaFF9ntvosu4LG5CH_8q?7^PvFUa1OPa3=IU6-mL_{^'
    '<BQ{r?s+sg3B{$bS^<etT_h1of?dlW3HC;d<0-u9n_Ol<`ZN|84=Xbk2s-En+L@0!dx6d1~0}XKtmwZYP6C&1U58Y#OHq#zg'
    '3}B3<W!(R#=YEEU%iHgJ57pe5%k<LzJ)3_-XeM-ixx*uZeF@BxNcalwJaZZxcf_Pjv~ikbB#;7b9=#{Woe&2FjL{j?QXYiA)'
    'FBeHf#5bd@y-#Tbm?~F6$%i`^F2i6#cq6Ew&h%FUM^B=Hh5KHc+Z5?01ZI33c6^RJN~%1^PwdNM`n5rIXmdEDO2_s=?DHz<w'
    'eR(n(9BFA-(Uu;~pwuR7tM%%q_?uRQY}Q>)ogQ=ZDz^c_%mliXn;QMY_(j3gIc>k~rs=bQFY7f#p(IM<lbM(((vmcpQf0JLH'
    'AE=>l}~Y#S<2V}zsd23(F5|E%H({SYx+^?{;WCy6kI%Ov)A#0<);(V8KpP<=H?1WFBtRjnVjo$Zn+s>eI-c9tlCFf}$~BS_-'
    '`E@(<V1ihlHibn618Gm}nKIcylQiqv1t}ziggdsz|#+b3)n91Pd!5V1pHZD`>a=)Xh*3*~bR38rbN4T}iBT}n-i^;fE*CCCZ'
    'x~9Y>SJ|L06Fy}ym9yU94i?+n;N;zhA<9K-L15M{?Cb9J`aN1{&I_zs|4oY*7{dc_>ZKxbH+^q&j{PAvKa-F*J4Xn~d;phqp'
    'mfjCvEhKB0)-&sN>y>Z3Z&fWR84PHOrpcnHSk2~gaDS_Y&)o8v?`<>5j1OKB~G#C?^iOZp@0M@BqUlI0{LU^2u93A080qU{2'
    'L8BSUnpFi8I$TOqp>ExoCt1^;;kf!I5)ijIsF~+|cBYsUYB$1UaVtem;!a4lhxpA#K&Vn8=k+S*zjr5xMwm=J`d0J4m%{Kpb'
    '0K0IirLL1PEmY_*e0slYl?YgGYQM4MTYg(FlOlZFy8%F@*t`L;|Vbi1_KJUWcV_B|V-`Y()CkONhoG7(rW$^SRf&FToYrjJE'
    'daJjDa10%n0?I+%D$b3qs)u==QnO_5M*5jxGamBKoDs00!P~UF|kz^^iK7V^-(xkII&Sxz}97Q{ns>c4muUxs_p3@hmzihL#'
    '_v(8TM)84<CYx3!0wE>UKK41A!SZ~k4TD}T4yZ<rLT=|)GHyruL!0-{uqUl0t&#aUzR6;;fZzoltXh$Y&ZDUGPSX#?9<=&fE'
    'E)Up8{tz_-(E`Xe79_!uZ&HvngV#;v!y2>Ned};b3s1-o>+ofj(uWgjcFG^*NkrSfp+cNTGbSZ*?nSu{o2IW%)6ez&4S}V54'
    'NVtfM-)V5Zn7(Czb`p+`!JGg=K98gC;L!4}vOz!58Pc1BuRfau56Dep3>Yt%$raaNz=p0xfxTTfVa#!Z(>57?VkM9!o2_OSd'
    '%mx<UG&p20>HKI!=YZ2x=IMAr6dv<ek{Ed_A1g8%pNKHT-@bSh=m@8@yh9(41ZK|=Q>-`mit0%EQ_WRLnpVVNFI_|{PZGBy^'
    '8Kx6;CNz^11(SphVql71IAKTjzOz<4|qI66{FN)+2e6?37Aq_zFdc%*(A^69uS6L4`1au*D7)~P(P;0URoGB^ZinC@+Hzx9u'
    'Hx?Tgi?;dy=wQfydzT<0#9xxie<fJxp<70|kmVc|@KgOFJ!2%)Z^~d9w1%@-4L8Z#Xnk!xRQ)5*p`e7UQz-|w@TqKAz49hjY'
    '-^_0K^h+lyc?%%iy1>gY`hjl*$#<!Q!A(<)lT=@Q1M~k>bFbi#c43Q@GGRk_?SM+()_<N4S=WAB8Jv;&>9XpFG>uXuPg>czx'
    'cZ)kJ(LXHSWB*pvt8vHecquKL4a+mnHbK8Xy^Pxil2h6M0NDK9!xU+(ocp@js85%bZ$kcdRH3rAItZfAt5%5%~3q_!BKc2Ns'
    'K?Pv}J=JJ_7UFCymd!O~sp0ZtS!_naUQ=3%kh_VdITL~uEzo9dd{j~4sEXtH8P^iKa0z}x~J?oBysx<!M}$=sBlHOk#<Oi5&'
    '%+T1=gEp71qg9PDxdTK`dJ=?tu96Fi~F$MA7HE5)UaLQ?FpWIczpBOWO7MCMer%7o86|Po6bQc6v0^NCvS>0<mvPmJcY{*F('
    'P~3AAjp122<%eK(ykwV-sUVgn1-oHTe|h)PS<s>xJMq>FnMedJf%d5npmc$pu&@DO$2Bpfb0vEW2yRj0&D~8pdoh2tg|tpPQ'
    '3^peMoXrS+NX(|NKoyNU8#&&PZn%4-3u)<N9QdNa_T#QlUJv8Cg$n^()4{oo<cD#qoI=YRVfi=(ELg4C=M$7do4~w#!v@nwq'
    '|gCVun`Eg|~&tW%!mQp4&V5;Z~h+cspt(Es9ismYt@e<(}yDYKY%h8e|#Z&M1%=-R?KD5*#$hqi-b5zsQdw`(%ou!n7_%XTL'
    'g_9bb&|?yXz2B~9^jk^lezT)S~#cH}XW00Hv80k4z-u!%#ZvBYQl0ssI200dcD'
)
DATA['n.kinds'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;5~>8u3Z2CfSl=Z`T5+BrWp%88evYWdyZ?u<TNB>)#q`vpak6HM3@O~4Kc0+=%IFb?'
    'KOebtnqp=krBF7pt<wKiqXtmAp|^9d7?jmb}3-c#I}0}Ab*BJ8!>|5c?OwW1yaiR{V|XqUPy^wC2)Jp7n>L#Nc8bOqFotVyt'
    'p=CW(kUSXa(IQOtT0<CTGwC_DD5}fWFU|G_Ab`JNf9%MM|$!LwK`!G|4tP`AJ2U2&hp<$-XsM%9rPC@)Zu*bp08o-*o#q@iB'
    'BUkJj<=E6NpG0X;mcwOis3=yARJ@mR<bdfcv}22`dHrr?CxUaK>U=y0wMt=)Va@^929ld{2Kmbq`6(ED-3vALZNBMlFTt`WU'
    '*Sal-a830#6fl;IOeZ>pnd0wSXSu5bGVX4P%rc6qc?CC7+d4sq2w%n8Cq8qt;re*uUe=dI3Ej;i*CGKFUqP~UK?S?&KN0QI2'
    'lP?-(E7kt*rk9a*1aI=F#J+o@z6WGBg;M*5UlY2yn6jg3o;#O_p8q*Hl%DH!?7-oFZK?639j)#VPtHa7e&0eSbCs9}W)zdRy'
    '&g5`Nn`6>W9v49)$gz9h|VQ$yPD+7w&v{z^zv?~_biiE$9dxmkv3s1Wcn6}C61cz^L_p;XwkeZD>{~Qs=6d*tV+z_c*rOz4_'
    'hMMoT{awQ5{`^nV(K3Qcu|N529DEVpR2&?i!<CYgv*lOAwYcIkqGLa)laF92ytL0S$%6c<lhVJHZB8j*{>oh_m1Fa<dBcUYb'
    '!+ufvs4@m9tI0#o}cLLm8j6$PV?OfDPq<Rx$gh{tyZ-nD)o<NCz_{#q!ywO9&1LC`ixo6TlMk|GBUC8oh~gy|0<m%3j;H@pE'
    'UnY$j7O>1+-u0nMuYb-(ro}o%|8BxeCWHp5DfJ~gI@;F_YlZ^K>HN(0cK}t)E8g3=K)c_v2qVBoyvXB@R-WXA?Aab=vO+f%R'
    '*+Pj?2RRxKjbxwp&OP=Tgqti@9i?Dz$}_?wl{tmFn^mDAwUZ&l6Uz5}zJ06K@Nur)ag^&P-!@Jw{bC;H#h2c0I}Tmt8gmZou'
    'A3lCUICDxTMVWxV+U4wUmSPgI==ZYfEeUDRSy0oao3S9)eYUL&JpG3?bR4%&xKq~*5mk&9JUh;ZH4kvev|!1mpEjNx2f#{#>'
    '}8enU#4DEjmfyz&_myb;+y3B~Um6Xu4m7ym!gwTZADPWZt=2swbwM;E6PG!sas91?IXInMh7suW~<q*Q};sZE-6NYEtgzhqL'
    'D1x$4|*8M|czn*imI%PU=s0mpORp*~OV@fH@S5_$`f-s<m!%P9gFN6xPJPqoT<m<)bD^y@6G;lK2b|F0)>v!X6^JoA<tU#G?'
    '%^dyP=&%BIPwd+QknxnPy5TfL1^p+q0%h;xL=PdNWi=8VM^MDTd25XYlAskC2Y4dmU!F4f3@u|5}MBSbu)G(cC=-SFvAzb*s'
    'M>~mUF;xRx(~bN2M5E9`L%&TA-tzX+n2~@9PS$3RJ>J<(15tc#?*~JbtWG(ZsA<Mp9#ccVp&aee=q%=jxt>OU&zM4QBM&Tg9'
    'k%vuEP&Ng%HAV%Ei{UKFyt-&b!d3<Iz5s++VCS!?0~ZYkWn>U-y>a{gF55O%=iBqVaJ}$;xdBQdRFVV+b+$ne`_>m2hqur^a'
    '@`ZAxsEnc^8dH2WwQ;Sn8@`+Xa7YSAojNP3b3tTk{9!lRl*D^jtz)`>%5zIBldG?Yw^mYThR`J-pDryl(3&sq#YSkkWMHd0b'
    'Esrjg7a7}81wIkN5IecpfBaNM_y$_FibbZK<pZs$i9yOIi#OJ@_^rL!(2l!?L~^+AXWYa_|E3`MJXtg9C9QV{C%^>Fw4%2H^'
    'L*Co<pn-c@IOe!A)dICmK<KV%?N1sP~w+F+uid3PYepE$?;rdQQq`vy~lyvoGT_!v&--wv98rAP$rYe{7TZ+JJRrRm+Ov*HR'
    '%8RA00V~I<>7#^LdMs`K2O?!V#h7rQ6j8xVu<83gBG7=Tne)`0!15F=3jlZuP#?hwb=xoMrNKYG7>O1-Ct&gRioJHjHT(d~='
    'xf~0_(i_Y_~#PMvBH_V4k|r6@6b&`-#NkUuWDGNrI_Qm&Fx%wTY4-Rm1?X0kW6C73UCNkM~SON+rekQxcZSjHe6s^qCYm;9}'
    '94vi-7=tf?%+<i`uQEXXQXX2@=zTrYtXAo`LasUgsV=t;n`gMt(1tDqMpvhL*c_aJIzJ59E$08_=!VTu+xn+hVQ*yk$E{S&k'
    'g6rXC>;nED#G=?oR-NfQM**Mm!?$ZKVEuBGI&TkR_I30KIycWDQ}Pv(iuD$++aV9l;W*WfmPzb`n$065^j3Kc!qhx|L=8I_~'
    'V^uK}=<uq7fQL;0`#X`JXNo4R)PqHh>EuigHF0<Prr*7@Fc&a<Hv80|nF=t0ffo7fx0t@STVBVh~o%1kAKoByui7;?J?+&u^'
    'cu*wx2YoXD>#y03(QKTsooXy{B8l;LM}y@7@>hry0A53}GUTigQIMzoA97dMDR@T7Ww{?aR0#(m?S+^nH(ejbdEj*y9wKuyt'
    '_0%#BKC*kO<d5_=o@0&5N%Opgbr40>q^gkvO!a25x@P7QK>gkZT|wy63oZ_R5WyVApU)~gRs@$7opiO@3n7e+ZDBoa8Aqv>3'
    'SWJ0t@tB2JDb=c1DobirXwQ&`#g;BMISa`%_@OK(7ij+67N)h%raY-`CJAl4?r*lWVH_{uWHiD|g&f25dige^K^M{eQh?P1k'
    '1#?O|HSG<)*4D4~lmbHP|rSM%S*X5AZrZtcr2l%p%mYxAu(zk|&``Z8}o<ku}Gozs?b8DV;kBMHhx{-X<JLhmjBWs|nZOrBX'
    'W0lY;n25~w`5P=|l{k!=N|1nlB1)-D?jO|boRh?e)x^p^2z2$*IMLAR>1w;8hZLH02yH!p7#D}6ODtf#5T>e5sM<-)$1vG57'
    'yqJ$Xd(%kk$-}5=^!h}X6mBwP1t9o4_SB#2Z@iz`4^iTS3Bw>-p1e_~CB!1-U`F)DK)Q~?scP0+ht+HynI11=DVPEzkNTO1J'
    '$k-N1~du7Bho@3iNI2Gj{seEWYf4k{)9fCtt(Mu@|MI*h8>_Yv+k+2PVJUt<zc)^(^0e_lR*k1+jfN8Zg|snXwt9~m@=VHn~'
    '@>O3{$D3aOpzF*o8Iv5LH2E7)U@l)dch>XvJ<WVf2>3DP|M?8z{h|o(oT8^)ctJ=K#325&gIHZ&JL@vRDsSFLPndYoQyeJEp'
    'S@ZO?%)s+A+JZn8bHFvqkC#YQ^WwPB&aoaP|6CSl<{c!YdtP8=Ot9*MoON0`OOnP(_wkb<rYrJO#7r2${fahmluc1M6WfGIn'
    'H@vKrE!iQCI5C^_z5k!+;yh`%Bwdi~4&OKPjao_OQCC#0F*4lbIbZ){51jN4S7XXY`(1f-Ey54#_jG8CRH{x2lyLk5Jr{&mz'
    'Qt;q(!oYMB-27>n%jCr$4E9V<|GVWDN`BIcUtcU76g|G;uLs@6)avwFcQn)e4*SlVciUD)txWI(lNul^ijI32wJTfD|KWJ%P'
    'LfvIpHN+q7Q6cu<PnZ&CmL+szq}|Dz8Fuv(9P#YyI7>?^dQi#=1JQWzgp=jPV}FoOe5QaG+Om_sKSsKF`ql>*2HWwDN(3xi^'
    'Q}V!xQ~}n&lPC2&-}${wpb>=^pnUL<|Z@oB!!X@)?<f_cSrD##kqqMe!RPTzuPTp3t>~z_(#qREyou(0mu!u7wE+G}6}>^y?'
    'Jvavdf;q0P+q3f(rPivZ=1>>T<b#VYKD49cmd&pp6gn=o8xVI)SDTy2SfiVe-)D}_j<OhHD?;6CgI*yufwA>)=Eh3MB)`S(x'
    'jwz@2Zt!Dm88;$aj&7F0dAz1}v&3kqzYgXYmi)0M@ou;LBpJ=l+&KLAkbl8i#Qlka=YxsE%){YpV_Qz9<1b{>!iOE~b8(_?6'
    'J+&cUM+DRU$fhm0+rtNli=>(vOHS?90#~MNyw}Z&t8je~tyHLb1`;672C@EtBT|i8QL;cC=3NaH$zTL0hC?|&C|^Cm@{8af`'
    'N16*qxa_v(QdT08xfSFYKvg5M7yzt+AT2Tmn_Yz)~>n8EqC1*oKH!(P!>&?s~IO7H!)IM>d!OP;PO#Y4;gq^)TH-NTZwzc?D'
    'Y7Xw1r&>VguD8iE6*H+1w8Z2L_NdONzivWFamKzYzV}b<u^<(=T%w1=A`vW$@Ye*8l(j^chlsiiSWy00GJwiF*J5{9+^4vBY'
    'Ql0ssI200dcD'
)
DATA['n.records'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;J`g*T3rAhVBZKkaYcj@4?lm?h~=X;l@w4u4LoG|6OttK47wthhOw9T#~OjA$07d_@'
    'A5`F8)j4&Ru!19Qgx^&J`os@9KayP%rPD8pE?R3G5qw{y*?EzYAa`H5xKF0%GA!6>pfGdz~V2ym1>Nj<<=?Ng~i1@65kPnTa'
    '(V3jz$^Y%?{p`qigh;yg#S%o<IiSVux3gn4cDZp32m|_ad?q{<nc>kA2lsJ9EL-{m`hkiYHd}o8P&`m=`E>3?2PE70dun|2?'
    'ua>joebjJhwm^xni6gwG^7dj-+3rPp+h);T?OwSzCQ26TihP!#lB-&dCW$)!raDOm+zi_+#4p5=GupuxoyW;{sI%-dp1S#a!'
    'FUOn(fTzu0L<*^(={HKG&ASNzQG5eb{5>6LL;EnOEy5v7>#uTj`d%j8eDaTN`_0LW|RN8Ax6gsKTx|+gYd68qGZ9kJ#8~Ryr'
    'I~oCFe8&yzE>`mU-`&gWBb#fJQnTgktp3y=W*8)m`T|~$$ywjc_Rw$sWb(eyY@0b$H0cabq(n#vOe(RPGzW>2_FU61H%Cqqp'
    '&ZjU^)0>kI?Pzq!~|_>?*@eBZX`zK(TY8XhF;}8qyOqlmZ#HooAg%OXBTd|Gh0%+1Y@yow^|FHahw!CF*WZw^%;3rl0nCh0A'
    'X(>gdLFMcMGa&Sq<Z^u;l*DWba<iRQQzw!ON9f6QBChL<+W^%)U9;jO1Z=-%<X}zy{W;S*@hG*<E?xJRWXHaH&>;^H5Jfxj<'
    '+<{1i{^e8|>?(XHVoGh9tV+fd-HsO}+5COAHM_?si(-y48z^4qzc3zOrAytiwNp~+COl(2uEXzCbG$vjZ5bI~t!aF%%?vCgb'
    '>Y$$4AOcQ8_+YeN^?xuNoaH?{NzDeLxJ5h0DqZp7&CdwGr0^$<_*_CuzYm(KJ0LKe8cPZe*<RX{m6|yYmloj!n-CDHRyHf0z'
    '2puyK*g<6$ety-6(ND@dq?OEE*J6Yyn`R`4$#!>8TW8UzXNHuDL$v}>L&Z56&@)W(G_<UGLrM?K*8E$^&;A@YZG93Blc|r;3'
    'MbxfV=DTEUE(i*O2s$Uh2KOjt0TtmaCE4otp~CCAex2$JL-j3(&!*jLlJV%(epCr4~f!{I~rI%*rJ}$m!c!~A66zWiSe)b{s'
    'fXj=;lzO?TOTy-w3E@vk+V2G{-ibW;`jUYdSP$?OHZ2lb~{03kSZ_jZWe18^$RAFaVN0EmLWMNSZ5uRizej)NbGY3w+Dbo_H'
    '4kv{H#h`3@Nri*ZLePM*oI;mM%TqLhbXPAlTQte^oocQ!7=Pic-+wKWSzox&iww<Rs4UFlu|6fOTHDrjTqr|x#m;;#759!wi'
    '>2WoTg^ZK=Fk4{H)P&MEHxlq;UT2OR1sy1J29BNcJ%n#)dKXnAd+ZG6L%xizyI>z+O{tw#-6%Exo%)sB#B2^KyW^QTs6V1V@'
    'a_{a6<rYhq+G=Y|W%dTTPSeLTP6P&P{}r#^-$aNs2pxhY9+u2P2PzH0Rag>&5Bq(fSzY0bN4YP)uU%?Ytx?CT+nzFckrWvuv'
    'Lfpm)=%=&tw?J4y8mx9P~myY2eaux=d$^HY@_jsHKH}rYfVz~+3jBI>ev3RvOJ42FjZ99=lu4(FUm-Fv&)V@%D#+7$-BzEWL'
    'nxV$;jxWEsO$3n+8hh4%G;sGk|YXIi`8&lzK8<n5zWFbewq6+I4gr7TJ{N&IG@Tb1!V99{L;2K_mA|NaqQ1ck?q?h=u0_W9>'
    'wlK~Hqw*lJBU7a5nt3{K6Rn%DOWs0ZNrn+kp1-L}Th>=KjKBCTET<>J`Vp}u&7ygx?7pg}6U3jxrZy>`V7+cC$Lu8$G^p&4h'
    'm(H7`s;;_@#yoeu%>MhPidPT;sIlhG6T*Rtf(+jC}Zj%>BKN(x-xz=uDbT4?h8`*&TZ&B48C#S(LvfvZQ$r58nW>U>ZxjQEw'
    'f$M|wEO~K(4-mXyZvXdth_R(8s%Ugh3CA;RY4z8&+?(A&Q9e^X#a3}tz?bu>@!9VB%8=R5@A|#W&)1QF%h~YyC|&{$4b8p-0'
    '0Lj>iCbzJ1SHT1&>_glTzjS?S$fP*Vs3Gfg_Y~A+F>KrhNGL%QaIstfFf@RuJWq}DVsR%|0*8Qk%UMi7?w=G1V$OiT|l-4Ar'
    ')bm3NhdSS1N_dBvY>q(wNH}W4QO1pb2#u7S|d&td9qzO5FK=mPJxpew>N=KnFW-nPx%>O2iKV%3ZA$GCZ9m^e%6YWlTO#je5'
    'me*M-pAt|?g+US+rN2S<iq?pLm0-$BG`w2&<%|Bo$S0t6~>ktWYw%?dNzQ+^1phvaEQHwxR@98*IUs`M7m&I|*`s2Yc>k4T_'
    'M?cLv4d&LHZL_9oJSuPxD@~X}rm<Szsv;3u9yU8#~j%<CjhQ-e=aQL>3lCw~t$+)G^iqvFXV6QZrM@!cT*GYirZT8zvZQH;C'
    'uN?GowNE$TAC#7!__NAYrJs{6LO@Psw^))pD$NnYY%QD-e|yuZYa7cn`IrwX6{tKb(XZ=dH*Xb`W&BN*DYpH$W!95`v<j0&L'
    'HUcqbZ5@}g&RId@I5^&pnsRsYT&D3OGQB^$K=hn*EC3B<58e0+Q{1iDgX5P11aYNS?gH7?ZRF5rW+heW&VH!)~BZon}5fPRj'
    '3Jx!GGcril6b9pj`Ef&JpG{o}4vHApfi_tf<`_50$ZqNWP-h{Ca2XGX>v+xCji51!8OBpuskMQk}^C2nj({PYq@AOG&kG%4k'
    '~I+gN;bxb-;abw!P0&bT7d*`n!4VRIg3C^-sWG=VSeZIun@^rLEr)PS$W`+F28xNNlx*tZ_zD%ar!GS=1YEo3fC>0xHc`e4G'
    '11k(yJ`5f^r(N2H|d^V{30q{)QIY|8w?_n#T6k|3VK#;%G0hC%~&I4^t9ROqkxOa1tkDAtab<VwL&wwu4O5z-?JN0)4w0~Ej'
    'N0a?cGf->MbNqEB`Hza>n<0(ec@fBnNnEm;s_T-Wm$yE)qW048E(>^Uf4R~6-1jFJEQ(DoLo5g3euVE?Alixj)Lo^SE4%!w8'
    'gyd*)nvVMQzQ8<Qz+(0B{$6L9bTJvu~6Q8qUJHBfspHdF4C!}YeJP~xzNoDq^FppLx5#R4%ni=;PQYFx7^F1M|c$AvSwNU*k'
    'L~2Kw5)$Z=U|PKgQ3T0cYV`kUSg7fhmRFxlb~q|4VZmEMDX{m}JWbM4GnmMOI8=D_3a~=D_swkPsxWGg`ZIV@;4PjHSC#+Vn'
    '0xC>9Z`p}Y^eG{z}mT>_grKunm@Zt5D%k$7XjP=C$Kc{(-fFxpG^FaPU~^Md|)RW6~i%-%j46<*VyS>JAY!$+K&XSIHN_pA<'
    'lPY=ewO(*nxTt=<*9M=S!`kq6pz$caX3k2yy$#g8|C|@Q@`3Qqhr8Y_cTD`L%Jo4E(fLX+eLol(RtfCE}BN$p2v!%G!CilAh'
    '+_~*L6$g6CzVZsit#)w7R`z7^P%D~|xPR*IohHU<rd3@{8Ai$kDQF9&6rtLEUXVAZ{SQ;lM8xsXk7e1-DCbUi=+P4-B1Xi+c'
    '66wRtSeqbT?nUxYL1VY!h+$$QPVy1xNyM7^shlXiql5+$;sJgp)drl5{tQ%M>2k@i+<zCWb93YFSCyQqnHftd@m^f1@Dvr{V'
    'c07E0-Bd9?2Bm!K(C;9llr@&Dd@Tm9*ANm|z8!gUigEH5Ik|vdZJ&6Ai0j{OaJ<a@%_Pq=Bayc}!Q8o%HAoRD-U^KoMrtRGP'
    'l8yF4~!i%q&W2vL`FT_uo#TO}J2)ZPJ&x4o=uE0yoJ-4xdC9nDFLi{}!S2OVjv%KiqQO|L0S-$htz>rQ$Yw8adPEgSxKszz9'
    '-;Xttq=n_JzMS%Xw=u6K}vzdBt*eRQY5;|~stYTVfZp2~HYtj}$u{E<eN0i~o*3+oc_qI*x6&)#n__(Y$wQ*v6Bg|Sw%OQwD'
    'Y;234?XL_tdlr<trp(m!euO=c3OzfgrIiH<*jUWIJL|{bu1wl}zqr;{EF=d<8BC1S0A8`ZX1ZF^GI}g_Rw{^ZI~?83G3N}<X'
    'Vk+fKxwGCX4TbL5TH>jh7SxM!NT^*F03Zc{GOPu?W^8Mm(iRvn;H?oq-ym?u{1C-+!>H&StSj*<JVGxb!Mx9xU7JTaOge4A~'
    'Ucm<2L(8KN2<22nzgxG2>qQJOr)7!eK(lw->t&6;m_B;R7zydgLGc&md*&lUz&Pf_?H3q|QwTH;o0(QQdjS3NC*vci=wmb(|'
    '{#RwvN07UO?^5)}#eioR=4qX+#a7<`jAD?t@^zRaX(JfwM@$2=9A^PzYw*55(8&s?}9<CavZDHhtB!)m=4*9}kUaM&SlqvjH'
    'X*wXCF^PKl)?>tc=;UvQ0r84{mOs9)vo`^A%a@ETbC*`VBG7bV?XHu?LBUq?NgK>kd9ILb#m1m$GT_!yCo|GP=_J-4vT#_*='
    'x2|TqJzYB;zZkH;YIxeYBj_Zx2tl@apK(j}+$)D7Zpb9uBeTbiu=YO(O<|K{?<QeKj*{}_eFDMh<B>poY$!BpFr~$<slwk7i'
    '>)|QPDqRvm2_Pqn&XULUT*bA-6&(KFySOXPEy7w<P~UJ!RQZLVS{)JimQ-$egiHn<L`%|jRG-1#;bpbcHM7E-BU)y6xHC;lt'
    'AmN8J9SJm`)r4kY+&1pQg)(JKv8IcWeZ$@!MDWD!%WPt>Et?bR7i`2|oagPa`98^fu@RV-^V!3NreiUBz($vf7)~8tOd12E-'
    '_d`44B$pvNe?|9~A>vPo;$>dPjUhL!;#O#BEKR|3eFi<Ha%&+B+d7}%uunV<g^ha=1<&nYc19)uw4LHVsB$31XOrpHn)!DYH'
    'dLszF$qwx)y?4YTa;UAM|5OxTK(MoXdz;EckX`s3ABJfux#z%!sS2Rj<;m2tz8tJh{Ela;)n*0kC*TS&{cOR&bh^2j}x!XS('
    '?9RZ}>w`DP@3q-G)R3<8TUO=_DX(4|KOtu7+@%pf1kQPRXlYL|y4vWszOO7AzK(}!a*R2yRi^N;rW`RcbW?2u0Cmf?-7nGxu'
    'KnC2q3OiVXV*PkoYtuJBps#~D*X4Q4KWi-P;yGt`+h1?w$WJyX<AIS9yx6i<C1(;+0R47V`ZLci2G5akp)&07SaBslxE^d=k'
    'vj5HENHSG&;{?oP}fC!8|V1l!sOFsNv}IQ4!-rN#olMAMHtsUPGl+l@=}ui`12kJG}mizw?Cs$#B7SXHk~kH&Sf^uhs#dck~'
    'ZSEVs1SfzOib5M7yDR-9K7j~J79ZW{dTroY2ubpocy2uc#e)0KHMMqZmw8iCoK8mokXRW)zI*YP$XM@B4jT{})4M#UOez7`1'
    'g`(gnuBw1_yugGU_qsF-2)G3)-vlsk5^jk!81#``xrfaYB_*6-)yQqXC*A>ZPD_|zp(5fiPy|n09o($y6G1*dQ?LjgYVAnBI'
    'W@zb+hU$grw2$18-cu^M3WPhN4f74<(8f)-efYYnxC{s0J(j)%`W`=ODyG1!N~x2gI#i@{hcBbbwHw)&L*Rx-U9w6(Zj3{;J'
    '<>-0oT`vW?|vDW@y@^J!>ZMQZCi&<LD?_^UXHBik>087LeK<*naH_757gImk-gz_?~3qDSK64+(R@pE3<i)5Hg11cMvdisiI'
    'p0f$@s8byhaVUihDMteK6`*-yQH7{xYEcZdn8^_pk~6XPY^5o0QH;I}af?fd2Y$#7DziDuHK*DvRVZ-?wJV1tAN%f&`BZ3YB'
    'NOcjEjjPX$md5CSwp{_;+x#1pe}1HOjH^ZD^$%pvzbx6<2IxE#|vup&wU2z}|ngVo}-A{dg1{Es~i6Rt%*JM7Ut5|Wq@(!|V'
    'yZXWXi23Z2sgz*iQb>6>049XG-Kj`AOYfTYLBGzIbFPd1@u72kwWb_<+og<|#lV7e~Shgi$&Ng&wQ!DE`Dvj7zkb@=v(&O?p'
    'w6NJsnF*ll+(u|Nr79)xDR!y~J)@?UM~`6~6EAk@TYqJ2Oum=mfzS@wRPmmh7r#AE2_?O`*!7lfgzOU!fiwZT^(kS!lU!=y?'
    'NSL;I~}}B5PaQprO?NA0{s|>y-*+>)=^iZh?hHx<Zd@z05Ty0>BYj1-|PhY8pOEG5ubT<_tY95_yO|BMp*-uovF1K?QS?{r`'
    '?L{kHQ`)zpT^Y$Ky_`pNDGq=5_YVRY4S=O65X~*f8wObsTDl^u@C0Ywsf*9Xn(_Vf~ndze$N!*_GkWJ6IS1{vrS2m0Yk)f!!'
    'Iq&IHJF7yHP?Oexz20J-zE4|hyt-mRNARF{jsk|=OLFKS|^C&uhP0wC5O{R^In4MS~bSVQq30qdOkpul<{<M^|Meo-(6><iG'
    '=D_Bxn>8B^t`N0p|5GTCZC9Fc5Aiy4&nEf{X@xfl|=N?9u)vY8Y$#SU7<&9VF;+;S-Y7{Rk>_RZ~(5--1k#iSENT=WFDPcrN'
    'RnW3>XLTJol_TsY^1BHZ1z9uZVt{qGze|EwfCz@XQYYP4DhiYp0R!k3!;t=M8axPEfvdT11qsa6SXPtSSPb0eY$bz!%h5JDk'
    '86@r@rZ~*wV@W-1Qh380YJpt4%E(5J3fQQZ_m&J|KVBCd{z1aQ!XaW@@WRQJqQ&Wn##rF>ty5F=hcwU>j1$BcJ0hq4_9sxkj'
    '~6+n)}m$uKbd(RS9%)nd-GRx6B_USrW=w^tZszXla+{zeAu!Tz@QIo8IeZif%!6%GBmzgPM;~hMo|zfF>gwi$xdOK|8Xb43U'
    'K0yk<=8GBD+<{0gt(sI!{!#63jhq87kIndiS2Tx+kzQL$P-PyZlgCQwM*JkpZQzv9ha0vE0_c0_n6Z8RK%Ix7;lkyTcrIbz7'
    'fMJz!WaN*cD@Dk18PKny>&Vehm<Rq;jw1jk!W1MN1SnhNt?#A+x3IXuyG@=D*9&}{$g50irB|{NvCuQoiqe8!L<AyOBUsN2c'
    'tpn|!jEy8l5r|2+H23y6)SaLo?S}>}p><zZD^~2GM4z!rzM_spm$vu{R@{r9#Hi;!4Cxo&Eay^=+5O;uU3a3e2Hd~mkpZ7LV'
    'NK~y0|SZ^sEt_Qx9Iv`MsCJ{RYSvOM-92w5*UjtPx?rgUHqT)_{XXzIrb2I{Sh7@m%`rv+L7o-2&EsaG$2zEn$_4>1}vF6Yd'
    'O>q;)pzK<tr>p;BkV|H)ysDXe3$h^wh|zEh=4rrpp%m>eh;?{N;XlH<@oa+KMXLKAN*tUljz(KI@!B%Q1vf&Gv1L#s!2-2?8'
    'rzE&DRHK0o>%e5`7l0C~}6XMLSwHPN#*&h~0RTcYTl{<204m$x%rV{sspf#IPYO7;4^MZhP=QyG>JT-PuW5v^^@X<@K9VTRg'
    'rUs6<BatjRX2i8G^mg(d}0-OfXR)T#5v{893j{$c0rGp@2dNm_3-Gu8`?_LjZ2sL!Ta_)quUv6YUsIT6vDm-cg7yh^0!_HXU'
    'o@fow<{-l!6ZRFP&0!_wfA?BX>hL`O%>Q+_dgb6esJ&w9YIFkz{qqScGqT?RgJ>-Lq(<mPBNp2f&fh7tG{&be@b8Mr69@HgQ'
    '~_*RgqQc&IffNTP9Pzn1;2GygJP$gEjMTaN}q)byyr_AKKkPc>$QG}rH#FRRLT;Lb7KC}UOvfnuui6RF;ZN-(i5m-cU?Jx8C'
    'C8(ix3k*AN_pKqf3MhrI!^mFu}>yuP)zHB68fpHqJ~H9acQ)xZeQ>H7PR|;7)@RvX_&t-4)5{3J@BDkfHI@d&a1O!inYGvo1'
    'gvuTrU~0T~fIT~*qd6@P4oY>A<^Xu9Z0|5(GX#Vb&jwM8m>_c7XFoDWM<M#UgZ!jI+<=5K=%q1|-GHY}GetbHSXA05-$cL9P'
    'swT<X@!28@`K*BW!k<xxNpr<MnR8pE@Xhok?U|Ybz(BO*$9L5AZ&Qgy(Ax9dLDTQ&$nP=-KUZ{}yrv7dxDkbTBw8NhHn(XyB'
    'p&zYUTS%LEZB*{m76^W5832PBwbkY^ptG$t235H*Kp1k`;Jf7$xUZ9_-iU-Wuy5)DlMZCcx=4c4lA$u90&&NY*j{8cvgsC!b'
    '4|=rb?;*^{qOP_z_WE7zt8#I@<Fc`BjhgGg?kjEb<u`4=@;i$AB&u^GR$;dV9zw2nV7s4M&21ow!!@darqm0x_aL&?X{S&VE'
    'Qz(7x<(S<DmutN+c=Z*YUs6nv45f@tHI3=e}5V`fr%`4^zSI$_{gQ+SO4xy3L$I;OxK!ux6XKpC4r<78qwuuZQSNs{cm^WHD'
    '~NRB@#{<4ih&Hj(6X{r)l3-H4bt*hPxAXsC@Vul^tcmlW}duQ}qodJw;uwVS9hx(RGy+zps!j8p{%+AZ;oh_ss#!mO%zYU;U'
    'CS&I^l0NG+29Py0rNRO)I2GF^RH1sXm6oi_2KYi<@aFS;Do*ux+UczZ&|0WOX=m8*8@y%=xE3S8(_cyILL9SHs(=pjB(Ej|8'
    'SbxTuA95n4w>_UQBxN-W_hU-UKhKzq%948M1yZ~qh5b)0RYcr6hmpXCuVvxx$RrrgJFfUPnCRDk?}x%$nf|EIHG5C)`A6Ea!'
    '_~?up?{r^JG@c<Y6^q$=3@wzfWmXv{LqUFkm-jnp^OK&>gl{!M+3$jrg6vvICgcR3t4|7JJnN10et~IYc(BY{<Rjrh9=X7D|'
    'khH{e`{1Lg1-+q=F~s2n@QjX*QCG9{w0GC|7cyH%g$6>kX(||8vNeCim>4+N(ZyChigF(x}N(2jg9@nnDHbu(lk9aLG;yJU#'
    'Kgjhz1uVEP3MAhcQS7=sWZOdBKm<uGp(R97Xz{wZyE&Da4!k8QLiF$?f;Qe2)s@-`ufJU{L0Mnz&;rA4yBBh%C~LCC@qY`28'
    '~*3tw(ZaPVYgwUuNeQh?4XDq~PEP0SVVg$TXJf*<UUT;<lOwfLLslS2|5)MDiSbxT%XX@g4Jrp(YNxR`=fdJGBxf$eWg4aYA'
    'HHgC^pC44G%STsJGuUptP)YfW+0lXMGCXyeVN549UDf1{q4p6L@D?b;_NJ@91o!XE;f9VerAFRTCM{WGmYe-g4pud$KA|Euv'
    '_a6|E?q$rv6@TtZ!f4qvp?sr!(QM2HX%}tC#)Q^T1ZW^wtf;_WQ3s@;A+K;Da$zXmyhse&0807t@Jd{ii$X@<^RSAYrhbzCS'
    'H-!bG2DP;~c5&ONh+Njb2@@;wM1B^=mU%G6aGG&jA#+TGCDqXo}O<zQnwFS-h@b>y#Heq9l-oVl~WH*<dJ#p)uGSSI4#ORkT'
    'k~HEVVWuG^<&q1`*eIEM;YiLL;K)K2prw>ue#BsiZHiH)h`J%t+*_YL;I{59_UQfB_?guh$f%RKB8_$n{CbAAYW2JFtPw{8Z'
    'Z(ylNLKoz2-)wk=>*6h26(9AWPE~dX-8vh*@G_K{)$euJ72@xYwRD*cQ2XZvRk{ozfG=AJ2ERr<b^s!Hjidx*8HB5U}MMG1|'
    '2BiC&3Bnz#G4N=SIG!i^E%}UH5!QpnvMT`=bvKw-Ww<T+G-H`#AIYc37DF$gXcwTX>pJ-7{!uEa2+z^E;M;wBju}1Ba%5a($'
    'CIv=)X>w}ea<MZ)4)=E8X)lI{IUBcwjdsjZpZJBFW1>98hTq&tKUicZs6U90d#>11nBaFwe_3eYGnX5ojS`|MIazm*zP9*5='
    '|`;#5nxs=WC?8x$@A$xt1r5qi*QrdvFInq-ghIm<i<5HxURmD(3QhX*AoEb_meoSk1{q+}Y(adT}s<w@ijneh|*O8RT?;&}s'
    'wEKKBwgO63Y70W#<<5!M^(i15ZO+XuA=Ik2mTh+~$&;$v0ySSyu4w!*0ySy2<2+S4a)Ow-R01d$?bvFb<;Ee#6CB#^UnVe~F'
    '?MF;iKGn-Lv75teM0WJ{0fuoy`=~Y?BUkB^yJ^_E`a9MouzKx|!N%fbdS)AaEPkOmxGC07}nZlgKq=}Y+=Zj3hIwlY@hAB(('
    '%n#@=d|8-mW$a=L4T$_cpnIfHs<*<{7O`9#OqKH=gC83!Tjsa=7***z+QgV{lU)$0ftH3i2=j|Pk5uu*U&&QtKG0uXT*<0x9'
    '2PyUi+<ciYLE}kp~iaHbVp<|N5%7vZ;X7_<K;{^@fvAZPrkf~#sirMYMPGLWw5xAYVUt409=4}c019QcW7LE#agR8v;4+^k}'
    '~`4Hr%391-_aOV{hyQpSSyR1Qq*9ZsLQ79~I<rP~IM21OJIP?AAdO?#rsT@B(Vm6;dY{^eW80Ro$CoYrxpF*ca0({no@{jo9'
    '^E!7zOlj8FyqyqdBEqi9B27h90tX=1L_tj95GsZB(N^W9vRAL>xNnYldauIT_3PDA{8ZiX(V6#>L;j<^YM2bR0VL@q(&PH6*'
    '5g{-CnG1w)cjLFY4eQZR^x!Mb^+_vaZMd<(?6`9WlFh!e#r{2MLbt21MuQF`~(2`GD^GTSySjB*=t?+OmlC8c_Xxm45p?O&('
    '^XS_dlMh!hX|oB*nvs?eW16}yq0|%dbJ!3gNyUTAhW{M0SMid9h%~!wO&Q5M<lvnLKwjXfW$&T<0G!NE7nb3>iRTlME|685K'
    'F_^Bj27rFPAMcRX#rwXMkFeB{l5ge)7%-MFF<)o(Ue9u+MAm+T4`c=LEV|S$>b5X;Dae37c8xPq7f$5rD-j8^x+L)q-cVSf%'
    'e(Jy5;vVRkGd_O3NY=ON=}HWF|xylI!f`b+E*=f%32^cK_x`oPa`4{0OQrf&;NGg~eJid80QTNF30FLr&Fjn`le6drQysjR<'
    '<xfwam~JX2jpl&Aby^zL9<^OyL!|FtCrlUdQ?KdlTeJ?d=NH3(mic2-ODolmu0Vu&%T@3{66fYRZ&cwVb{o#vlOBvg@Jb3qX'
    '%!V5XGWHK%U8g7MAlYI_&OsZX}{%IudfHr+P*%+ov6+!>Bk><<<J>}6ent?&<A3?6~W%r><YwOa=v3BBj@nu}8ac78Ltse@P'
    'q#YCuGhe(57M{7U*Vo9)MjwhYGL`09q&q1d%l!pxSzKc&mdNJHvCT7O`x?5q{q7$+fNc!Ub;<eA+|I?>^GK&8`-Z)wp|Z7T0'
    'OX}8Up}r0#+;TyC*$^T^#d2Fk`KbHwu~8khghK+oA0%N-$Fu!q#x84A~Z}LO3J<IUPtBsO0*-hX0h1TThg?Vg9CRYAPirSaE'
    'eOG4{4wh+R%aWW(-}V(sqQO#mNY4yD8^O95xVjn-0<DcI@Nm4`*V~Ge^c7sOIZ?<&eb9Bj8Vps{N{PTtMLGrcZwCg=+4m9#<'
    '0{#J3P2(cx?gi>v)^5coCql_o`r7iTex3oI*+3QT32TAym^6nIW-20Me04N2!PrDEKco0H{M$*Q+}xS$W6%3Jcpua9l)BX@J'
    'ZvrHJ{D!CiZ>2tonucTtMbdVe$j%$4Z+aZO3y6LY_lZfb`cwSq%bf+O($okYe&CvMtRPb%k9utXpit0poZE`J6qkvU{$&Xmz'
    '{HHWbl^VVRoSH^zk;<rbviy{V#PsEjO7L)&v^#W>v+6uXmI2f=hIx-S@HbZn5nX_lDb+yxn6O&QnrQ;w4Y@&DZ^t5|w`|@U-'
    'uE<|JBt+}fTWStb;pqPoL`vMi^4E2DE6{#h!)uQmihoel`W5lri$D%6{aK3UltVMc<&el|8beJ2WLmzu-ADFPq3<$TaaaG#C'
    'h^;qY)PByQN=%wFtP!YIy*L*}%EQYn5z-ZrUQGdIJLPuSA?$r6w22y)w_6VJd!CD9V_e>=Z90yz<o@p<~rD4Hj|f)K^iFUEw'
    'vaBpmqm{s7mp*|9TZd-VH*(A+msVKO}>3ti8Zbl`nW3O;{y`HUM0$>CKrwMs57%?S3ghqk9l!0x5}B5)N^0nP3?9Av+c3}=T'
    '0cz}ctO*EHYPdMW8>}{lTqLG~|AJ9bciZtB&rZw%x{?5C#8%G9kzu-|6Zv1Mf=Y72@Ht`{rww~~iEuCdh{%mh+@HMHoOm6~O'
    'vPVAa1<t*u$`ogL?9r-bFJKyA#d3S6bMy{t5vj7?rslGgLbB*zQQJ+2yyarXNkdEW%(3MoEkydmHZficIIxOTuwNd`3WjA#*'
    'fmH>MK~>kkTm|q@C8NHxuE~B$W=o_nWG#O!8ICKe8kizzV@kOqZ}}}#hPn|1t^HaCKb^v6-4tn5*<u9(<Qhh6^}2m8)q{!?$'
    'L$27w`F38QA>5Tq@BuB@-!2jfrU?icSx^+*E&q7GM2s5VgyOaotLXL)Y;o;LMUamn=k&qWvUV;uR?tWT+GtMVGrlZCL%*iBz'
    '-82pR_~P1EYH8FwJqXYS-HQa?mQ<x{FKyb1vILWyGGo9z|7pUxQ_RrcutK%XEL%ng(wK^gB*qP!j!6soDwrY4!l+broY^B^U'
    '?t?$fxLX*3{6gw$I00C=bbV0AnU0~rQ*{`y)?V*+DQ`w6H`mC?c26AwMdg%AQY`->xSPR0lT2F*e;2IGMRMa4PAJpT~_ZoSJ'
    'u{#yV{i9cDb5(o@V4&FeX>}}h#Yj*xuzgw!r(Wh$>;-v7E5mzov;81A%a{ohXj3L)(^3StJ+n`bN+n6Ss64x!-lydPi8nH-_'
    ';;KAcY&Nr7K5TB8U<}sx*J~ZCvW7b4;=-W$O}pV&%|`o<(w(8P^%q}>T`Zn@VW7wA=Dc84=O;9A>#UUuMLd6RILJW`ikNJ$_'
    '49+f53rSzPCQH)&O7t2p_KiB8Ej$dLV-As+9?;t&a^HtePf9F~k@#d3>7Bh@lIS4q3rCMzR(M^tuN{3VRtdhj#eXVwiR?Qaf'
    'l$Je9CIR(jF`NQ^ajff_b+MS@U5k;XVCx0x;<<c7pczsyh6yArIReh#16?2tGVP`K)1Vh3eZrV5kzy@qC$c3>)i?F~q>%Gas'
    'w1NzaKt`tm$iq!u8hafC-Cl!WD;n-z`yJ5mv{RQ0LsMC_?wlRc{*F>7y#}#~Mq7^;inQkaO%bj*iJcJH7v>Nd4m0KK_-~o}Q'
    '8m_55q38yYc_=!qkqIw+OhX25<(^u7w2{v&f_xemx7&5riZ|l4H?C<(-oIUwYeZDKicpfUF$BeB$`7*gF`nl9M*;g<HWYUIH'
    'g(AUO<#&8`+ZoIN6lC(IexAumT&yI-ik4O;ZkZUFek>@D`dC=qan72Gx5DSkOsqH-xM&lyb=O)l8p_uQ6pHi%k`KD4xUN(Ed'
    'SEo336Qs?DE%mY!8^@HT@j(6bpRj*l!F)8^z-@t#c8JW>QjwTp|i`BQ-bd?nw}1D@J0IKsM;6(2sNm&@v*!iJS*I6@bQTKlw'
    '|{ZNFW{6If)<&Iodr_~pWH_E_mchNwE`Yui)gr8^PILtJ~&Ay>G%N^(p-NDRGSQw3U-zL@I}N4vnxC3{ksxD~L7zgJv%6l6W'
    '#@ACp-)Yb?*clrTp_zEn~uAd&Gf$HL0Y$$>qj>5!z=otANAVH~Qh!*nTp9R$%(fuzgX7Hpid@>o=YXWZ`eH%BlcT_qYG`C1+'
    '<L#V`)fB+-ffOV81L`Int$366cR*A~l(<R!fOqKKt0w6Rt&G8YRCKO+3j~l^)w6S?z6Z3!^SD0v7!?;sYYAO4sG{N{>v_zy)'
    '3h@DOmli<8pHFDkfM8qjzl1T6ns&jFXI7o=akN|z4Ax4;S&%<R&eUxVpe6Tw8KG=!v<$25;sVB?#*esyAEZx70_>KN5Z_ntB'
    'c)^(&Q{}@NhujaS1K<XS%wK^f|o<i3U5>GGP#<xbyD-O%*jY(B-TiHfkMOBn%KBO-mUr)k=kXDe57#YFUNlM|g*ibkH1@o0h'
    'Ydm-QfYR%H!<pqP7@Y@^R1^8oH7n%}4AE30XyIzE#PJ*`B3J-*6G6TM5=4e7DZiiSq4Td*ss20ZfIsYdy$>yt}t;)voU=#lD'
    '(#1M5G`nlLRRX>aJ!aY#=L=Vbb1HS<9@K$MOIXDEm%HgEEO$ozpOwSzwObczu%qIuY0cJIeL4i0tE2TmBGlT_HQp9DMEKHgN'
    '(O0}J{4Pj_mnr{qE8-_`t0D$0TkmXc{`jgoNlI9?HRr_xqw5wi4YXIbl6cIw)gCkUfHZnwE;p8|?Sg9z*ohZtViE)uZ5Nxav'
    'N`Juo|jSnEHKP1rXMoy)r>ax0E?8SZ&l~PQ1&$Q>+7r4LsC0LbN5h^6Ye~COP(mVL{bPc1;HXR;QO!KyaED6BcPhp74QlAvc'
    'Ng?=IME0boR^C8u~IeVo{q(fb{{Cx<+2+?H_A`k$`UGJ$|PYD?)$m$Ufx&tRxuw%TH+98m|$~sJxFs0eISHHBCP@aDV1ro{w'
    'om1JN0E;(kEq$3!v(3x8*;Z5F)(nqXRl>eJ2V?a^yrm98=M@e@qqxa&j)sR=e%YToEXK1nkU16EVSuT|-Oajy7yz@<@5zt7-'
    '+JlT?p8Eb9NjA-y|OGlkO{`=*;`kNb*P$R2~3n1{%GMe^74MfhQGi`-xGoORhp+Lb|L(F?>L(|Qo=LT_nlAmu;42B2Il1%Ll'
    '>evkcG*dk!W`PDn?lLj~Y@f>P6%*`4dE!DFpHjg#_;=v?c5b@N%sFtAYgNcAs|3=VeCd0nJ?rrV`Pc3|3Libk%f~zRiVqS$r'
    '@O#IO24@s52OPL`;HbsHE;>B4Lm`;Amcy^$INL1f+(dOuUrv4I#Td%&X#L1HEHTmOY)>^o`Vr)FEelJJc42aK^qi5#4{0ijd'
    '&&9)<t*gc(>>3Q+|9NpywyGkwdhl`6j8tGqJWXRaEodwOc5kF{0fQ9WgdIjp;02j3wr=vd2&22#V-4^jdV+>c>ErOQ<9DMJ6'
    'uA)hEc~*J^E)Kwe#G=g5js&q&Y>lF4i*9KYZ^=A<Ru&Y`R{z?~LG>!jHJbI4>}G(h8?2B+l#aDDTaZT^?`fdKFRKKhIUkAdr'
    'YKS3ddk&4)EQN$@=!+By#P-g4m`yM2sWOp;RQUuYza<+S{<VMQX_pMo?ZYc%Xx1~bAlq1S`fY#1~RCB>!V`V^GtW3OYa3JSn'
    'U7p<!7&8gUA{|)c#jIinq)(o3BjG;#aiIxyIu#->SB_o`IuLM>M(YMI`L0@+1W;1owO=b>q7p`|`MRGxa&~v|Cj%SXav8=Wf'
    '|0kc@`};J+N<AhTFeWmU3(*mpy!;oV6f0X!x}kA8X`1u$s(jjroi`R^&qHqji^k%bOk}Nfu;hIbn{bNuj~?JA#h!MK`qK-tz'
    ';z6*^-$JfiS?4SVbUUw1+Vq;IO_Sl~$i^)O4h<<0h4Px+QQ{IB%3`r?n6aX-E;&AKXejy<JK$VE%gQpgZDZs%M*tCRdBE0o#'
    'wGURO+J5UKCN94);HAwDR8dgs2n8PeE5O1LP?A&0f$Qt(+Lx1u5ZUvfr3kf^4QT^wrQa*>({?8VU_oVTA#%j*c?w#lbkA$WR'
    'VsVzEK&YAR_$-a&w{>A5ZJ4T`uZuf>9CuEvZnc3@@#6{QkIea-(Gv2LKhY!5-vlv9e-4Iyt&&0l2dwDO&B|-s}6>g5(0-N~Q'
    'uuyVxC@j;!gMber<B7uc#o9<jC0sR$*-<gE^_$J_QBFV3w;U7wTY)P2<RTOpvohsaQmO<Zn{iEJWy!8WzlvSJEstb;!HBgz$'
    '~WQcl)81*M<#ha-h6=x7>(e9T{i+NW5cJ^5yY7!vss4~@jwS!yDqO4C?`^`u}bB$cEakbymhi@Y<Tw8*~Ug~&p(wM`7Ly{1T'
    '3iP%5xze*;W>WH@*bL(g8mGHSwxwBqT`jBFs&xF$=09|D#OAVO`9Aj&;CryuDovaYNgAGau}X&Prgk#R!oqMUH$Cfb7IQEM{'
    '<Ip*xvyETvZzzoHd+Vt%97Qz$t_TSyl1G#Gz-z*Z`~z8+@hBrV<9ju^+y>AcbOsJQ6igL}Vk2H)qp9#-Ni(@a^l<6)s@89HX'
    '}xpn-uUqoL4pm+*Y|18VdtB{e-ffSGg4m@vMpv2uwjAnM-G1DI@KLod-ylvI%J5M-_y(`)UTmx%j6TkqiDId}}^db2kN_7QB'
    '7qbe|FrKa?l&0SWFcjQAKs$9FJLC83PJ|$|v*{tSy{)U{_qwltNV<c*n6!f}c`q-9ICiyuaIaHED9QRrnQ>cnwnmTuIMDN_='
    '*}_gJp7+?E-4Q(q_qRcl#IrV|LR=}PF0-d#|z?ZTdm}xyF>EgV}R#OCy$lz<`*-$%oDDLG)x`Z)X_6*9kZWCOtu*mI)}dHhv'
    '063Y{~Hp%RT|#SfDd<zN&f|VyA|x7fT9Ed7CeNu*hHx8NY-Il~-+({)x-rfl0g>`3Vzdu=6)eY3ZtFSfxQc2_1ZlQR)QkOw&'
    '=O|L16`9Lt{}ckiSDDsW^AluLYP{@110Pg5b1fmE`E)xwH8h{`!&+qskh6Gq}{0ZFD<o<l&OF1e~3CI3i2(mm$Sv;QonXt~S'
    '@f7;g6O4cg%`_Lr8Cs2l|%fM&Tho-0<qyUS=6+GBdsKi!fgBkVw)JG=b{sK`7O;?Hb6<vVCQ53^YCsG*OFr%TBj(mksZ^PAL'
    '??m{;?hbNgp=Tt0Yv0A>HluV$r*GK<fB>o?WQGGo{M=iw2<MkO#t!w~sIhPVz!(te`(dA8^|@z_`$(N!HKJCi69OB2*-g>{b'
    'Vjigs`IQU&UnQd6_Ly#Sla!Gl;>GKccq@@CmKY<ahaEMyGbn+%9IXv5-hd;ttQ^Lz6a5VWh$S9lmfoN0LhSp6y}Ofh23Rx8L'
    'B;{1+};Gfb|wqO5dF-Hi@-%o|1LiXZ?_w+`bJeCXmbpMl|~@tcAm6o|k{${tvtIko8okS3-0a{brj6?R#ExUMyi^m1CZg1w~'
    ';8ECfs>gC$Q`y)zF#fM^&{gDlH-uTEj1jrj{zZ6K5-@&2wiF(KBif{Wk`qL}gJr(+9{pCTO*u4#G}vos#johX+*j4hGfGYu4'
    '9x6VuZ$ps#utEC8!K(yXkL!Et9jeetwnVz6JFbwv_Rbj?Pc=*axR@Iq@5zp6<tH57q)Y@>Xt$p}7>zhORp(wlC$n0a#90#<m'
    'V4n7V)jX1qTuJBU=UN=B4;jQ-t|<xEmOj3k0CPAbf+^)3T=A<(Wr%Bse^dyPa4QQ^P~L+6;8b5fjv-QsT`jmm6GRMGhB|D)5'
    'OBtj*&+Gv?=vv*8nJ(=Ccl|MQQDw^f?jJl)e`TW4?D<pk3IJWb|jAm>sB;-0Ut`1(iz6fnd?Ughu^F~E*mpBjMz|n-yFr2<l'
    '_oRMFYPv4hxo=3)0~`g<anqAnjm~nR{)4Zai7%r1$s}kNtQDLktl2ck?V6cvPT^W1`kp?KY`H#mf&?+d$rB55^?moZsT(?(+'
    'SHJ445tE2hriM46h;zGHB-R(XPKdr++aYH+J?rI`sWB3tyDKJO{&`*__`OLJvZedybq3fsPF11>z@>qisCj7_NOvpIf!DZPM'
    'K)7k>d{Ih1xm2vz=d8%WL!_lBhvguLG*qm}^*0>*@r|CU2y?-(h1|Q}3|0CM*qmKzC18rEaqNN<{kwD_>wl0y$BfzarS_?RT'
    '8{I}v5leXZTbwvqA<{0gm!7HItqGmOA19-|j#-|qx30MdTshffK&A^Zb;U0m!Ua|cq_^%i6a5lvn&H<d!quMMM}crv#cF+M7'
    'l~;E${#RL8F@9dKy&X!V>8?dd<-Gig#KHMgRCckD?#Km8v~zcS0_gdSC+$kp{dL(`sHcVd5+574RVsC??X~l1HkjW%`7rdoc'
    '~U_>r@(7T)=$Be5vMT*Wjrr8pn7<;R`JcAfAJ%(rgHFc&4phO4w8(8CZ*<O{GwjLJn{ehMT00RKx!82k}R#RxptH1(a7;3Bi'
    '4wu#}3i;m|M&VctrLXid+WgvF(uNWQWmsb-6En4#HzKM9xkcsmwWbjZC_J0pUoVD5xmlQ?p<Lt_fGFQcGS&I4%_r05A76_qW'
    '$A#udGk4EtcaaUH`bgjTcIyBt`w7g!A2r`#C6Y}h{`uc&ruRY4`%*?CB<WS_h%7IQMla7ma?$gHGCB~^SpT59h0Lk>D&4MT&'
    '?GYc`aso(ZN!Mo}zjm+&Jpf-vw;}iL@cDy~3{8$F(|?W}GM6{;b;83f#ZM~>y{GfJF^>r8oqectUe+eje5901YoLpqax$*@3'
    '!ksY%C+}>U+~&loXxkP8^#Vu9^x;>>1s3plC4gUBp1N81w6E^3S@m>?Jk0KM1L|<(OO-TpHKUIXauiM(gh4ZYc*7&u14n1vx'
    'rpb+Pa4AwX=CGI77-1(C(*{^!H$xda3dlFpGTwYwt0-gLQlXn`?>Uc9Xjte;{pW9{!P!gpDlm#UhKHyK&q!hVDxWS}SYkD9e'
    '6Yo?U&aekT5Wu$_Okmm{|rFH;>roNi7K%KU%*oi$`^>jj)ebO8(g)la1N*`y`+39Mfr(3b_?!L)OX#uPR~X|32L8?!q?Q&%+'
    '6)i(BVa)%!oSah52e|Ojdc`@V=J?k<@&g<luyx=1a?@v8sw_7~W*qNkX&dDuV!sJH+7IyIF_mzK1m)gd?v60vbbU}9^a!Qh&'
    '-@E`SE?ns*mp8Xw1Ta1@&=nlxWo-X@g_Jmlc<}ayg5K_tv3_iDF{ofuxRu!$)X*S)(zh<?sSJ&MAakf{E0yko)aa%JlAtl!C'
    'j(z0atRb_1KgW*gf_|5h0$$hSUo$WIX(HgfMxv!OY*pSwKXpK$12-^O3pjOHk&CC<!dL;=3W-xLe=()%eeS7tfMs&oYsJ?59'
    'Bwsd9Sr;M~C?>mdqDDt1lW~G<I=xEot`GAi88Cc<1RJZ=mwh5>yFjd0%5n+HxtY)t|xr;f(KnTy(LiT7?tr<n;P^<9dt*fUV'
    'Yxcd9{HV2pAmDO9yBXz`SsGkMl~zOTdtLTI5up~xDyGfNu(z;kW4jf4KeCywwpcpmX{UD^iEOlv41$+_YjbsV%6ff3GB`4q7'
    'SeYX#19|Zw%J4s1Ue*#^P__kB6lpl3-u*588%x~NQq?OD;kvQEtPisp@?(4p-XEl2`UFBzas|#+%8{9tNuMv}pp_-7s?~f<J'
    'LA6in*2$V!WbR~#Ioab6&9<3DH;U{Y^ZZ5hXv8%<y-C8lTLdDfzFDsw>6tluR95St&bTL{O?9Wr9@rj@>I@;U2S$M(&GX=MR'
    '}-isaSTX0hsbqr7rb)b?tZ&b28YobV*w(yAnZZlmh0`3=-@Iq-6rRP^fNs2f^9M~rAG=eQr&$fl7S1C@a46F?cNNmdPqP)b@'
    '6axL902Tb|gTIod;d!qR{CCp2i+NWLjaR5t-&sh7Pm@dLFw^SayRzJdwZyWgCB8_-6G>5W->tPCrLFlklCpgxQ_KpN8(~0PQ'
    'Wg#%GMfLRU43Dfl)^`2jWV6r#Gj%6y*_Jw0)>7k;egu)xBwa2nqKvK(xHuDOsP7{+Odolq1SVQu(91=|d!P<HoA_k^>O6Egm'
    'V(R=eqvHT>&j8xad+O*_QhXkGB2qp}HE}bI+xRAwlqyoXAyG?H#iBaASFOQ~Epko7u2<sBhLZ{<~Jv)aFHl$p?McY176^`j~'
    'lP^P=$DoA<))fxUoF6(Y@L)^Rz6FNJrrd_vIW@jwQya_XBu*>i)o|`F3cfAGXd_}Yr+%%6!VFmO*sBQet8=l>kvd$By^|##X'
    '5+x8)PzpWU)Ov=nv?+HV7zU58wV$GoG>D`(qS3&545S&t1#f$;4<v6+++eiP?m*ywV!1usU+UFU4Gv0SvEb<PkDK9FGm#;C<'
    'zn)db5n{9Si1}z&`}>2l#c!l&*V0Oh#Jk@cAykPn($uv(w7Y2u6h(HOHXh=1%@Y<s@ry^%`yqf=u#DIsN3dGl}Ri0(%k!kEk'
    'pZw-B+NNCnum79i}-&5m3TKW1lnjK|Rm*%~M&Dwm0iqj#F`BIETgC6N{p&H0JgOV69o$)*jg9*dR-wh{mcG6V(nj3uBrImHs'
    'ZCS~`#Db)6y$(h!i$7!_c7;CXbF-!M-v_MhZR}OwaC?=Ip0UZ!&EF!~(N_rvLTqw0?1MP$}ufxDXDb*<m@=uMf??eueI4>9P'
    'SH|NG2w#<@6~W;lYdb-sY~nO4R^kQHtSYMc7Ht;o21RM@jqcn~v=^!-LcM?DmPR%{hn+gA&hy+ZmQ<U1rqkvRF3p3}cD-XgT'
    'F7|n7}fl<Y3P!fW9ni}6|vZdX!XI{{T5F>_-lBpGy(~#ZLk&K<k_s63IsOcp8>fdRyn4*qPPxl*&W+V@AVL)xQ>i~4cS{Q)G'
    '{5~yI`fmA7IF48SI4BWtl9-$W|rV(qvEw&&Ea2?!QXk$Y*AxP_JoA7stOWnWW^>eh;pVn?`A+Hf~r+@N3bgA5qCVwJojq>c7'
    ';%uo9aZWep#l`zLND2#A=hPK8|CE_la!JnNKc6Y7}juW_&3ex`bsPxG@4u3@N;$kPMhq(HFvwf2*;b4B$V0&CN--P^xo;v|V'
    'g_UC+HgV59^<6iOL6RL|zqoLlxH!B)+(>>VLeV20}y>ak62!)QMe;Du)smq6ZuPySn?PU~$D>E3IL8@i9+O&T?N6>Sdaj+J)'
    '{jcOc2+4PQO{ckJga~dqoV@w7FaNq<_<Sv(%C?P<c!n9~6?MB97Kon~W4<LQZ01SJOOMdUM^%I&J>a);7-u<3bHV$*Y4j00u'
    '%$%(>uqO4N&OatZvyt7&&w?*-RP$RVnn|Y{dQFwlIZR1z&Lt1QOXU~!ZB$6%mLHv>!1kLGH<=;%<rq4k32_*9SsZq2d6U+rA'
    'H5M>(LdX&2>>Ozs1x)04v|*uP`A#AQF=3Ww5<RwaBI=PUBD7C=1e~hevv>fiPhTI%mPM^28XI$_ua(8ri~!M<gh*If%D9kD`'
    'cadAVeRKgzPJ4m9iTo*vy}O^tbHKcHzWSFlKA;>@&3fwY|))^`NDRI}GyqLsMQx>bRBDwm19oZ1Bh3mJ*tIh%5{sVRS&vTRI'
    'D-8wmsX83JcW0NH7n0Bv}qxM1-Oc+2f5bZ_TC5KO504Nqln5y9CeSDGMVQe>_2pZVFpq;jqZN%|a9<7aluFST&J65LzK2t1!'
    'IMOh`w#Rj%d?mqWb5IL>C2@(+)(VJ(1zy1K$!Q-vap;mJK~C}2#jm>)bG&)J_9Rrnqgs=^%bVKpIFZy?1T%|TRnBsd)b~D9E'
    'X;1J=Ow<AJh}?e!xi?@rS;ieE?2u7tauaN<tr#lt<y9;*)BBX@w;Us&bw><o-J`hieY(%``RQ_<lUX=<hLie9t&p`ccM-dk`'
    'W!l3O^!kY;eww?4<{|=ugA7Fpfcb?R9#I_If}+26aW#A`~9by}@MZwLu%fzsW|(Wv?h(lOCK~QpuLRN)Ie%C}fu4(pWFsW5E'
    '8m;7#q}5`8f<uXkv2Y#SFlaVkYHiPJpZm3;0q*<&!?ssIJe8Y*FCU?KdP(Mti4A2ane5{*E^YT23<?LG}eQbs4DqDV0B47Wt'
    'yU||;md@}`??wsw5w%F?(*zP!()}JgjIxpsW5Z0mi2sT)!fb{uf`t&d$HA9-Ee_RqHn`3BuN?1gZy*$q0zy%y2K2xhFq9doZ'
    'VX7?Yj`pBGb%g2+ODd7#_b}({+AEsV-Cp2F71q;*_DH8F@nTNpScZS?HE9(*B{ej7YRikzk4LY)V=FawLU$2mfTpS!8H1wxQ'
    '@&zvl&SEs3FJ$IWd&EQ7&9hP>x5HN1K}bsV?SRFLc|W5(~MDn0OP+k$64MGryg?HWU&r}GbN*3U1U!16lrk%<Cc`V2`zxdc~'
    'e*3*^AzE>>cgC_uk1)$r23qTissi{Rdp1zJtu896cCuU^Yo_BUVb5>%{C(gCH^ZJ))fKYpMX2$a$EO2pd-Z<k9eLHMc9iI!R'
    'UI02v&ThpuxA$%22RR-71y8Ur|De<so+0|7ids|sL=0APr?kG3GIrIm*2<9vTbH3nk)t2(s{K3C}lk@tg~4aZ@HA`MYa?ekV'
    'nWdI~{qjeyVG&n@HPGz2;-DBdp9aISEr}*IIWH#nZDpjj0zi%f2UaW3rYXPNY2FmIut3In-AsGt^P&%|@PB&po^O~ET4)@01'
    '7T58G$o4}|FO4eOzA*2Xr#i97aVL6v@d%2@vQ%U4wcH<89k3e0?KMp;3|lOrC$rioTuKd=d@R;Xdl@WCdWmrmMZuneBb$A|p'
    'D<+EvorAG&1B$2%uX_?-7LktA4<BS`RT0pS;oL6%Bo<TFC490()h#;aarByfE<hqZji_#+9m5jlCV9<rlPa*h*6)q;RSoZaT'
    'e^W-eu=mtr!PZ%s8m_3$`kzNyRn(irL=Esun>P`IN_%=_BUK)N?XoS)UOE^m&K(*H5!yD}gs(RN_9A=~|oU&R$ns5sso&Mlk'
    '9|E3(fqpCPpXq+=ZjQ)%*E9CAE-bddo*Bxb9VT>v$lfvi%&cXDZ>gD`s)wp!pY{(w_^P=j*sNBCunVYA_y6nvtH^%27UikVZ'
    'm5=hSmylM}72b!@Q7N=~y#E#0gAX0jw1pvb3Yu&7>(%mep-47COY?+lmaGPyz()x;7gKHK`AaE*4W*|`0i1@Hyr9CnB4h7}b'
    '{->ICwN+r8KgaErcw!5N+jgKRB3tnNv6zyI+2uw`*$x#HrUO+&+hloW)<&gtz&7qDE|SW;U{w!{!M&t3dM0ZxKx?+^bUyhb7'
    'G7vIG}d1`_TvCMLvZ&aGK*9W8?Y@6EXFdz6T=H@nu1|1GD{b3KzR5OC=Kp3gCLPTew5}_Z$93JXeg$6_eA5fUA#=*%_(tdq4'
    '=TQMy~@Pk1r6*cbbC!cHSEX;|X2%;dp+_WD8c&P8MbZ8xgHI<pbP4ncPprOExmyUA>Ydj9*LcJqbcq5toFt-M>Qa_DFKz;X9'
    '9Px~Um2ETpFmxIL>_6jIo%hT@hmgpm$cn5WPcES`6}AsiA>YhFDGgE*?Sd!p!OAL^1)jwhUxoFzU~BdnB5OU?i#@Rb3?AIZB'
    '#r&<()J!`q(OX5a(rThHXILnYE_CNS@GclpKqZiET{Ml>4g~WAkek^1mE9zx(85#T&q*1QS%@*q<{>9<c!%_9&rH*<Um)puQ'
    't0~<oG7go4ib#Oe?W&c*Y~y^m__~;X4?uTIdT<W-`QvFgBR_r#eJ-48SJ|-z&lZN=X3Be{oU)tJd;Lrju;7$t{)X<vLs^+ye'
    '*Cb#9;ARVb2Iti;e<BC0h+i`je8qTM57lFc(6q4Wm*Z%N|pyoRo~9Zxlyc7qhe<e@P}pPi%zn-wMt=}Vs=hSOl-;~q4^~QXr'
    '`yPONH`f3sf*J&$NVYOvu8L+>W)(oim`|G>R^eP|>p9rf&&9YK0w({cM`C1~8<zndoLI-v%~K)_?MPlXzcB(dzIx>1{|!Vqv'
    '<N;#@Y~k?5-}&I0E*Cejc=H(x>ls(2j7hKt3jD|T265F>iNGa=)L5{tv}FYTgFyL!kG(pW68S*Qg`R6hxB`|ie<H1-^Z{wOs'
    '0{oH;9&@uoE=9xBg0=#$c0o#@>wkj8-LjWs(WuU*LXI{?;)VU(Sb75z9S?fEeof^KCPbJGMPrbUfL@41Hk3A^NVDAWvQtq0b'
    'O@VuaNemsFVkv|Xr*tSRYF((l87;q+`B9_bXX`iNM0lkb>Q1f=nVyFLLqNp*$2a<;2uv`hEv*4MeS;L<AfRhm425u3S%Mg4m'
    '5Ndn%%BZHBCVRRi+INKWL7Af&D2{pjK=Qw2=Uh^iS#@RN0~8coAqNfsmVpe2dgll4!SKktg~8D^?&};Y1)D}mr0RluZkd}d;'
    '1%-^9)abK_G{9VyEqTWZST?Wyu@Y2ofg{v9vSUkiBc&sg_=Hneje_+203RukIsGF?$#%0NLHc?Y(hZ<k^~Uyny{k?D52#LWT'
    'a;p=<c_`huuGTXw~U6^kYloC#VLHf+k)J1&~{C`*tCVi%<)1~~dCzcR#q9RT~`^-k$Q&)o8;@vP?+?&?;Y$GzMG7P>ycCF9Q'
    'NSCe`o`rC8?N$2={VQ!if8nsE_cu8jumT;8yimUu0`5rp?l}96@=rB)8p?`Aw*h=U0f7*^;fl9TDrfDvq{L$~h5AqbD&=J4Z'
    'n)g@dgKk@k9DGv&`05#cdG<!w1uB(T4NSqKY7d2e)0tvma)+|&$a;x0QVAJ^Y6SZP_Bh4Xs2#*%O4kf*-nC{<6w_IRo-4xlY'
    '{lR_@4B;zgi~eZ>nLIN?L8!-iJHijbhwDNRQ-hE>5OhNkl^GnONu5o5pe92Rau2y)bspgvQ#HiGDZ<rt>rob$#59M@Hs4c?O'
    'hq-e_3N4L$!MRi#cfa5<Cc~*Tdy0MM83I*Tc$0>MGg!LvBwUXE^p7qP#a(*bu_gX4{a<iv}P|6y((f>!w%7lIq%%T@r`kru6'
    'x4H^i$Ia|?n^G@aU=tk<KwcWMd8K+ux}FVIcaDNI&Hgu$%Mb*KaHn%)g6DO0vj4O{~PL%UdZBB-4H7q1WlU>Km`5Y{(}&y=>'
    '{&-#hZ;X0e(e&j83LE-svwip`Lrvk+tbFyWbYF}{eevz*PbZq|{+Nu-45xF^X&<H>3Ra`MaT{Ve_?n8dGff^qBbjyQg0mVnJ'
    'cLtd<%vb`^;L%VplwLn@gra(_X)CP@;LRrtHzY0BdPRC{yK_*W@t1yiAmd^jVeGBRK>@m1z{o#_z(a~sE%6b#psB>`SR?*!q'
    'S~m}>>>C;BEb#Q=9%;^P~jjOw>zWLdgySmY+F8j;nEmSvlKBgNSxd7M5#E7Y#Bad)#zFMI8diEQViciU2%Q#@z_Y7GqQ69W#'
    '>uwNa@&RQ}Pk1S&iYUl*(3IXsTrZScB;wmO8`25_iJMr`g~#t*a(w&t7J>O3AVhFGKRo^ol3M|2(tH4xlP?cv2MoQD1{v+Xf'
    'ew_1&v<h+Sx-DOQ-Mla`Q~hNV?R=+8lp<#to#qET&?SAi8LI)jRDc~nXsO_DelwDk_lJOA@*Abg4|g0;fZQj>k_p3y_P7}Kk'
    ')!JP<8$LiX7Y#TDcidfMZdlk9b>LvnXK%|=m!&f^`d%Isz=6)l$t>*QM(LBU$mGCLvyF$x-_8v;|KDl0*RZ*aZm%tIwzUWZt'
    '((ozo^%rTL;LVibo1)_IYVW{C6^hcPe6)Q%9ZX<Wtuf=LCPKoNw_`T&w}@<D6{hIu98DDIT7z&>aH1IjZ+<Zsnl*7VdKxI;h'
    'e8Qcm73r1{Q<woW(0r41H7LmBD<A}Bbm&X>Z_|-M4w4;et|xh+~_-59AyFy6ra|qJk;UQtqk%*6wHW4?{0{tA5G@lLi~8>31'
    'l$BCFluh;k>=wr#|qHxy-H$h-P4pT`N>cNY_s<lf#d{8QXDDb1N9C2*@trqV+l%4ujrQ6lU?&iLiR>32S+Ky+$t{lLuC@l`P'
    '%f_bkD)7nNvG5Y|SHGJeBRTI)m;x0Dh9bfBcFRddK0@PJc*j;sd3hami_^8zu~gH<PTyrjvXN{|>CgfTN_71&CE{7d2F$xQx'
    '}xuaGYetjwu6EGm}t>zj^(s~=uf*;BsAz59f*`;&IVXcSQ`_`pGHz>=v?scNMNGY3WWLX)K5*A(WdtHP4PlPgdKvCI+NPk$|'
    'B9o!&vDH~^?bc7r)S*61%Ery0{N<SuH0$}US*(IoN`P)dDd?HekfD#+<Bis<iYYh|G#`HSZN3V%9NTFs;z;u@U@fWL(#y2m)'
    'r;B^YXkn(xp7}M*;+a_#o<gWU|=L3=_7bV=183gXsk1*cPGtbIr*O`Ha*}RPw~PPj2&9~pM2woh;d7@mJzGp@M?^>o#X<Y9V'
    'nSVD`~*=N0ZW}Ng#;_FCR0-$x>wkDmq-7Ul`NlPGdSv#J}zc1;TGB#xtI`O0-}d%E)l5f>SFDtolBn)PCh~hjjDb20?>Mu`n'
    'z>n+a?zt0jEs+4y7mtdu*$;j|Bkm{>aK(<<2tpMP09iXTE?D{9yTIP~!=tcD~Hj^5zI8@Y`v#r63ND#}}tnxz(3qD%yoMi`G'
    ';mN<xHrcl$5s*Qd|#;}n|G*F-ZEv!^GiSVp~LK~{Nw0OR17|@gJxJB93tg1K75t|-LQwl@_Psm6)(^3zWtAo7O`&pPRU$fPa'
    'Sy@DsK+nCd7hKph`Av=yAb+H)$*xG?@}>7gM#$DCrf<ZL!xZ;jqSUnD5u~wnddQ~CblLK$Q<Av)M1mw@8mQ(dSxS;byGV}2D'
    'Pc%a*m;3dI~pqk-v^n)x3A~tc#9u?%c_~(@xHd`GC<S0Lwc)wD^j)EU37-#E6@ihN=^yKer!*%!%OO?;=gfZoB-#pGlqD*B2'
    'URLfpA2RpyH=MeR!lzc@6@F54>jG!S`q05URHBS4&|<1cdZ<8c8l;PJR}G;w_*iu{&&f$j(+WqVg!eK*NegXB;b;LxYm#x>~'
    'i;{aMXp`UA*Wku*nAt856RAT7;gB#hYQ^w52hujh$rfL-{$<D-pQ+DimWcd;GA?em%1kxrDjP$Bwood6v}2k~>CK49qoQcXY'
    'ua2iz;vteX*HU`fGT}qp78x|kkP(n37qoCdlg<Rg}>@ja)L$fa`y^*Y6A<H2A*{>dD1|evQ`=Sp#*c8bZJ+(=*)vD}Rg}R5G'
    'Ga_T?zE`4*)JJcI2|L>Z(WL@skMerY5es$3Gs%+ck(MYd7H%j7!*+#tf9+8FM3hy!ulxvI;yVHcnR>``5Gn53*?F{s=#JARA'
    'L}lttJQWc6oRY>gvUb<7eV3|?^`<{MZmrLt0Jw#ZUM}5mT&x$Ki)U?r#34)=9XG#ZW)-a{3VnBFk4dh)}kydbWfdJE>5bp12'
    '1+vP{CEBJAH@)U@jtiBUKp<6%zQi?$lGLBQ3!8Li*b9&*%xvRk1tD!3+EWfGGcK2uc2h5qBtrO}RIM0UEu7HZpk1nFdD_kzd'
    'tf`gsXYl@}X(xzjKaZP<OM+5+F%)Xzqd_8^g-m7k7phCc|sDa~axSM`B@7-`IaI#cpISkQysG0N^Je${h%;0ElM*5c=bV0=o'
    'M3B-LLy6s&JRce8imNYld?Bo>g)&pANgnRgnWro=<h`lGI)$#G98?S>h3R^Fa(1EI$gHf~O`;z?O3DV)gxrJ`Rt1NQ+19ZLH'
    '7&hP84_vG>LwdK3ESVM|QWQy1V7Z}M$KbA$EC5FR&?TRIITZs+zoQUU=~XOqrYj_NXxi)=vqJ|ZC`QR=cM-rGE`9Qx6vmqa0'
    'vMRPBW%x;6G^lZEpuhK0f?HqG<Su(LGKanN6bof$I0l)FGkY|kcu=YFg4`cVS}fZR5X(BEiMno9X+g;$z7&YfK3I-JhTsdMw'
    'G4CmP;0=rO8j;4vM^zfh$td<SVkM?qfiiWkc>tZ4XIR+&E{dXB~Ze`&|3)GN7601vKf;W+FxRFW6Q#6o4T|s(fD$HgxedJ8B'
    '@?#Ta}zkSJF_;BF8Z6JBT(csX+i4NV>lcc=huq!#XL&%6f}8#Eh1f44XARCWh?4W*Lb3+K_q5RF==r1x>c#csN-P^jhJ)T)t'
    '3*L^E8HnR(Ij?f4ZSBkUBn3NF1W|0PQ-i`~>;16|KLzN2z@0wyMBAQ!lYK|pm^_F(Nwo3}`<R=<C8!b`OOLPH|^M4bU!8(^4'
    '9HN9+ZvUO9-RcGb@Bl#c6ALNv2ExZ5>W=MTgrFq>WAT>DaSSDJ^37vzglD4PA^j@NouzDG2F#~JCo>b)9eTB+Cy92CH8ac)B'
    'm#X3c9%v453XWifI@IhuXn5l@@T7c^eHErG2{dVSE4doM_;*OnC^tGOz(^Z?zrnKuiMOrHiI-*J4<ngS+6~(64%c01wPomfC'
    's|9u<*zT58rYqfJNkn{Cq?KZ<NRQqTCwbK45-nAx=(`Of?_uNw70A+t2gFeiLP_P5eOb*|Nn4b(SxzUpYCeXkwqN9W|Xz{~k'
    'rV|KojISC@7WMv6vxNMaCeI#cW&dw)tRJS-WM(>e<#O0K*QlFcZXVig3~XPo-v>M@E(8o+WjGGbDWXZHqPsrv{Z)67j(MI#_'
    'Zry}^1>>&=Dg^c&KHL!#MM|=?6y-8_+x}FE6s!$eY%5V6S<{R^t7q9Dy-88?hkPB4ksjn?7@J;jIo}Z*%8vZ)5W?Z#}?)HvK'
    'ye}xc*Ux`_3KsZ8D8>M4arvpY`o;B+Y5Z`@0(ps6hTr<Y8XAYg!tOAU0I-A6_et=lAyde_qCrl-AIZb{7VpFX)H8=yT!Qi)F'
    ')#AEdPg1@?d;q?t6L%Tt&`I~0HK<}s?dDq$NlBeb8sb&=zeu5p2;j?g4U?}awmHHScBRlle~Vm$J&7EgejA4s`*wT(N*VUs>'
    'gtldZKdhba@VsX0&nM4{*QI?b1?9xGe&y7*#+sK!W5aby)o%UfT8l(bkjJU*d(SC=ZH&+~sq-&s)DZxzsqDQaA?67?w(24(;'
    '*Fl+L@}I!gACV=(w?o;?{<9|X_r;eq#GaxPMzYxKQQpeZ%s3Kbl(E#6n&wA+f9jjb)RtVk9anZWks%$!uxA1Vi(v|i#r4G4|'
    'd2mU?NTp=iX-40=NWFSwDkE(A<%&@Q4(HbY4p~2<EUX|&qUM=QO-?I6$x?25emBQE&J$$>41%LBQP8?Bm;SJ5wHG~fKu${w!'
    'TEKJq6wQOhF%YS|03`m`=IL}xziNb9dbp%H{IXz+G8)iqP<hTfsmVm@BeNgAUmk2Rjgrl@(QTb0N8yYd1bO7^5VSm^yt2eqa'
    'R{ZU3G3(J8^&Uhl2J#kE{EI9k^z|~7LiuKvVh%a{*%Gb{T8rNl)bI3KkIWq9}v`)Bi$f!oEIMUjym`+1<5envLTL!WDH%5oA'
    'JW;5ffHJh4scb#DBVur&AuDWV`EoQuuS2J!c4=z!QNwTZ=~@mUx0(7|TuwgIIv%?;~-Ubas650g6r?C)};k;_;PNeioFE2Z3'
    'Q<u_F@avF6yK^e(%lQo~5IsficO1zHG8Bd9~~ZIgxjbk0b`lB(G)1sZK|?l5smE5V9uz27_<A;q=73iei=RVdrB;{aa&X&FB'
    '*0o1dU{>tuhfx%fQH3WSpt=UJ)%sl_Z*cYN}j>A-kG|~_$f<rEOFlWKQ;HzeMUtfnQBd;L$63st>4YCPhTNcU6$1?Y%3k9bK'
    '_Fyn2viz3fP;ow1krE<#S{N0XK43L>etBqc=4~(yiprIz_P=9DNmgPYNIYm42{fyScPk+1g}{1vmwy?E_Yjt8gk2{Ma9dyHV'
    '2J`n=UBvo<0c+}-kIOOcuChY;SIhmIuEi<S`8m|<W4@BUo+PgAA&)t4^{x_C<k<M!;A~gP$!GZ&ibsAY}J6Ft}L917Zq1XYE'
    'w1$DRKQx$E4;4keeETEl!il(mC>}1U(ch)aoaOKLCbccZN~k@RmqIElW#jFj&O|4VHCRSV<(woY&UH+~^ZMH?(mKu~&;j)ZM'
    '$T-qidRrxF3;w64h6L?xM~0GQTbmbv1wNIq|Yjr+UVtUqnfFIGWJU?}k5pi59yfo$3CI35k4D+JWZ{H6^_@7Y!OD1d~{8lXV'
    'j%Gk8j_psbTS1m^e@(%%0ICdsiB-Mgd5EjZ>#&DZdwVBPJ<<XuXf#l6eU#P|!ah_-n*uZRlHegN`g{>Oqt3<nKOH%Uhr9|#='
    'dXIm1^!Ea7lBr~MeyR%w=K=@p@m8++qHJuY&%aq#lHfJ#j<CMc?tol`KAMaYSM~Ve6R3Dh5$a>BG)?_2fvMl{3c^+Ga+A3GN'
    '_X@)XNqoU+F^JI{>l1%d)(mdq&3<^mxpedwfM3&$e_W@%)qP$lx<2bPNT9iaCQ4IoDa2<%C}}s67}nfkzw1;PIoDWQ|+HzML'
    'J^<v~T+8Unb@SyrdQp-{&AIG1JlaqyI#Iosvto+q=UX)n+fO_JM4nr7Mg8G#52j$tN`HNEftZQ80_a9PzWTKzF4?3{w=SgQ3'
    'lIAbQMH&C>wV%Q*P9xC|m(PBMf{93RNl2?DlCpzi2iTAX{y=g1IHBxgcMa*&Svr<ZG8aNO8;60=PFng|i-20jW#r^q!+ORIv'
    '`&toG+;I&c$FfDvb@_YbA)g06t)WnHjF@`8h)5scF&GM^_XCXw}P8Zv449Fk^z)v?wd?YCqn?T1TL9EtX{V-*mtlTN=uCE!7'
    '?K5ZYdloj=S>s--$+v8BaKY3<W4g~0KZ?SPBCG|Vbg4r&U4y=>T3d9nYLKo*hA%-Ud2epAi`iPDBf8#+<*P!xa}qd}-izxyO'
    'BfOtX);*ThLO>2k#JNRyW9yno4#$xX8jzyO+xQrPj{a69MShyq1VM5qIz@5c7@AMnZ+4{If`5wzSj10T|#Tg=IoIb%ANn59|'
    '1Ad=Y-yA4!^{{edIj|vuXnTB>f#nkYmkPUk3ud@kyT&UucJWzU=k}<TL1!zF!~$Pi|}1LCwza(}R)>thuH3eOg?~FifHe9*3'
    'BkoO6Bz+e2M=-Q<bl|64}EP!Ri$@6|>3oZTJ>=tcdTVw(n#ASRaA(~dQT+j8fL{==|i^J(%CCR>IvbPHEybzfcd`HvdY=i!J'
    'I#0X}D&WMuL)-q5L?idhUi?<EB5pS<ujZu{iI7MzX^d*?!rZ2)T7h*~VJ5q%u-eUN);{uzbV-zou`H7Ac*17TtKk(0O;2803'
    'u~JrC!9&6VMY}3{M{$S+;%)<I$0b^nncX6k#fh;}PTW;+oP=~Fah8VTI;mceyeo5Vjx4_=v%HZqobo}mrUX@|H^t;J7|z?{a'
    '&gQY`r9e#u^aG1g}_JY6|Ig~%DV3g+%i6l@9<<Gz#`Y=2hI0Qw)^Jm%6Q?5INLc<@y^OTbvLzQ@yt#y$$95~z@%g&^g!dUcX'
    'QrF1WUijNj6Fv{by&ak`zlq>)jIhil<52C@(|Cnhz2KiYa+^DbeoxJ(s3MTQ`|$kWJ_Yv4GAW4UmBbneK;Uka?iEFc^25Ph2'
    '05*mdapub$4qEe9wuEf%>k+iD(`<x%!N2KtC{^2TmOV<#|(I#Ii76E&<$nHEIhNJd@L%CZ>l&Z(SyOqeqD%Lyp*w8TDKI1#Q'
    '-y{tU~Myl`Q4a!>Y+hBUWaPQ>3GWGQe#|sY02(a3={XCjQo#y;<NU%ggLpe#veC;ijVWS<2j^ry<wxSUI!(zN}^)gN|D42q<'
    'WyN6vI~8)La9VZiNP?<GDTlJ$L%8tAISeB6gj`p9{<2vyv3GU6LVz$F&UtuJ_sW^UcdVkg1lW#o{x1lz-+16`xnvIq9MPfLm'
    '3Ea7@)6&)Y@-DKb`%bp?@xr~Aw)=MS&;W=;L~jFa!Lnp5uupy<7?kkGA!_5G549syFA3_rr{=H<mMideF;c}GhLRPZI~}TV2'
    '#CTYWQ?Q4doVEf`Xh0X3sz?b4PSg_LeJwiMWvtWx^Jh*9Il&ON7zAN%;(5Q0eCz@M~1HXR8L~!IKMEAJ4T2qG8N*3+DolPxv'
    'wE-vJ&+Df%HxYG{Z4_|9cX6nL%bw-lcPH_Y6MYk(cCq{~UlBua6oUVxLnt@ctoQx8Ovhb|B`47@w!hu>O)or_Zp_iU^xwz>|'
    'bWChX>6Ncqz8w&}3;zJrWN`JjmZH<N)=Ac{VeWHX#W+dpx`u)vlb2R1WX3achW86B<9;rX!Zk6i8?4N7s?}hx;QFDNu?Zi6m'
    'eyMQfyAhd8);f9p-$S&e?C5`1aSrmsFZ2ce;kxsH;BY?1tq?ydyPDf=5A@JW_{?^mQ$J33M&YQTJ^<2j1HvASIfhGoCa#1kh'
    '4R0P%`H^U^qxKam^Qiyr-rwb5Y#6zC9OtpL0k;`L7s?-iBY{f4uRrZ?wK?P)H8a;Oy*2{oq9EKP*xZ!*Dv<+yCZL!*4m6o<&'
    'dy$19=+MWrVNVb?6a`1#(YEFOP0nO`4T_bI54)X*$22AM1_#e>j(}PmUBCp-(Bc@0h-$K<E~h=kuuRTB448Aj8jwffuZj2j`'
    'oin<A%wqZN!nSh3*lTPnee#Vdu=g8%KivoaCaa39XxG$x?95bw-u5N-Q4fZ5fwONTZz7lu_a$O$y(5ZIv-<?!=ZPgcr4I_l-'
    'tV{)BPcTMFYVzCzyLcqGdeAqeDNX)9I?Cvqss7l&~hLuUn%hBCZeNko@M3hKij{wP(auxx)WN0{ca^gxE9bguSFbE0~6UXUI'
    'LLFi19=&Bu01jjh?3-g>QY9rc0?`hJPs}>@5t#p*f>$E~!_}-velo|79n?yn8P~@Z^YIym4${KWbl`qh%F>)%TCqy#w{cS|O'
    'Eh7azo39&?AxI^B*uKLBZjc+*6>=cwc-c%zyWydh-?xDbeI!Y8bvZOpm|$fM7O0y*dhiKd>%u37FjF^A;BxRC2zv*M93;4<7'
    'no=IAh%akN@xj&*^9xxZOaqTuzu;x-)_se>c1Ys@zerfgUVCL8YT2%{$_-zA#j-3Lw})U00uamO7={oQqDu2r$CuP=;;C&D5'
    '!Y&fmHM7QF9$$pQleBYO2i5=cZ}ty_m^vzUgF7=5jqL02VgNszs#Wrm4+1UJ@$2F1@hGiSHgwDFaBUJlRXcOH4;iekk0JKT1'
    'LKIV=zW#lVmAwr4pn^0a03;t7nPfYk0t*1ohh(i^}R*`SO_=@SZGha1e+%H|@CfSKMH!)cnDg@G3Y;~jVFdoW%t?8q`Ve6Kf'
    'nvqKKa#>77s|=fEAI7q1(pPejAAmS!#%j8;_8_M_iKRi4q8N>Rsxa^%>;Vnkv@_V9KHN~XC>6PbrMJ$pA=Tyz{Z#YL-|X)Db'
    '%MTPyQ!#uW-H*+Z+j4QF%AEln@O$FG5M;N7KXgOz!h?$R)tR&z-irZqw_r(_V-|~PqC=Q^!Fqz@XMzDgvgT_k-vN0X2S}KAc'
    'wJePm)fy%h3&uS>-@7+V&<>Vm%Q)BoVpnVrJli=g)RmXj$v02X|dH74_^G0i_r)ms<tbLt%eYtaH|Jr4A}{8!)nW9ab%cV@J'
    'Ub6(AVYU3s_x(}+;?+PIWL36_nrpO3edDkx_jgi}x6;?dkz7zbt$=@zh+<uwRE!u)2PGqK$WE8o%KMfVW8)ZD7_ayGaV5-q8'
    'a*sCDzqEcAd0`XGwCLYMRm2~-QhD65qXLR+ZYYMz8+rs{PFg+((M!NoJxW540uhJhugx;pNE;})))p@#Y`;$~CI0(t^qq6f;'
    '8)sfuT@ypAOMAYy9@BC?Ilw?yp04wdA-^gG{``^`WoPGJn#{p0y(NmYil#QB=6OJ-*ldd&A|E9M{N?rgJO6F}VxTRltfA=0P'
    'HnKRd<|1Sl!wq0jak^IvSl(ndird4({DRW8n=$BTDxo<?h01=#Z(Iec)1mHhWzjx0Gy*}v>!m(*fQ`eVH>nk8?I!3?$Q@3C('
    ')B_+11Uq*~pV4AJR<?u)H``X|`aJX00V6rFy}Cyl0?!U`V2hpgih`xuY3T@>f9n_tR|s7&N#%fjK}Bb4~C)t3eT+rz1E)L2k'
    'vFLrf3ZIg{{afzY<?MzOu~$)gW-9uIII<H4yA21N*bQIM?%K0b0FK1t(67oOr85QmZKDQa-l`h#Ko!R8Fz;uam6iT^M2$07N'
    'U>gPClJW;`l8wCOyB~d<*^3gEMHTa2L>4ac0Osu%YB_+LFC<Tz4-wn%>v$irSwOZ}cr<zr(>jca|hB4K$W3F`jr47b3LgmSv'
    'Oqi;ssB4iyqd;B>;xA3(L^lMv|1D!S$s@tkRfqh0&WC+CXOpi>tn&Ug9(sv{vTF-gZ>QG4X+s`hq@#o$OChfsE5owkcWh|CA'
    'LH$UD;RGWFEl6r1|)lko`dTk9Y-!PjJ^tr{hXb{GOeEYP#y;++w;KSA3PddJXOwDkGf~`cKw@)^e=QPa5e%qWmnqAbc84ju6'
    'W5fkb7W71ryL*$4_D+sb&9{snDe!LhCx;{d*J7j8#llZpWsBJV?-3Sb94cONAd`sb0Vb{NC)CwOnh4*8^OrChAkeNIs~q1di'
    '-K!B`9_G<-h?24r7&M(Y?@5}wJUX52{SBQ5!%{(K#bm8q{1i6y7NY%pf`KG|@Vo5#GNY1cTGD9FsD)dkFj`CMllL%FD^aa-<'
    'e9%*VdUtPjB@Gsb!=xyz@k-tE1F6@FxLYHFES4>yhy8W`u^<8fjbROAh-|zCf+8aBlzNTtFU1UTpdn%WE|J6r<6TJ1bL$e&D'
    'Qc>|yjcR3bFU|%E6fd|`%2Ro?)&<|k*@MNB=irjw`pw3KQcu)K!Hx`4>)Rc+)BIatZQ8_aSeIz}G}*0ztwawaAa0@<mgI9^r'
    '!z4~i3FN`3;K>nCjn0ba^&O^QK629EO$pp@t+{o%9Hh8cl*O)+oG7z0000009qH&v}wV700H*Q0lt6(jaH5MvBYQl0ssI200'
    'dcD'
)
DATA['keys'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;8Yh5OI-jhh=LnY5V{hu7(>YD$e!hlzjQ_>i`Q;I|CG>H4Og3}KTC0?SeL3Tk`nbe1'
    'KJ+&iHiUP+8H(1Vw-p(kD?o)>cD=`Qf_++2L<!G*&iH4QPYe|$-1}$co0^Qib$Ba^x{fx3qg@DY;FA~FQWBvEg+}^slKd@0K'
    'PwQT-g3*0H#kPM2vNirtxjc*_0dgRbdkbvPpM;4TdpUupJT2mE4@9HQNwh*T!=#lMh=TI!>sBx|j?#VLWf`A-$&3B<&EJL-K'
    'q?p$AubVS==YkuWeo$Mh*hVdY)%%l`m@cqn?}pQ<PTY?(e;sb`^d09u9<(ImwD@BPsl7Xp8VZ~;GjMYoF7wOc)FXZw^OzP5|'
    'sC)@+H!$9{juYh$)C+7`MVsD@=l1s>V@r(&P0-ivSx#(5VvrPyZY0ckwCA%2F544yvZi+40yH!8=Gf}DbrK`xoI!fP`5HtBh'
    '2E!l1TBDw;U<Yf9PhZIx1H8@FW&&Owa9fOYTQUsFWsoraF}2FGIrS1%hUd=AWvN&jrl9a<1#{L)a@#zIBLX-xRmRbdRp{}JT'
    'x6U{!dY$)ksSql05TvPCuJ5z(VDAA0sJOg!He8T0E8c6XQ5r%;lPwE^Kwzj;Q<?U_)$V*BVTBRI(Qj&z`O19Pf&gGNQ|0pRC'
    'okT`XPs`*p)ihRn@#N$#wDDv*KO<>x$Uhd6st8Vh+Y7pT*9tvT3i=lB%+wPe7pO05V~ALEEjS@}8S;?b?biiMJ*Twv_BUB3I'
    'TS?Dr7<?ZZ+Wlt6bLR}5s3AxBm)7WXYeYftCOaBe)h%v(#(ygUd3H8knmMMUFL#PEMx+wd8GCilDw*-Dp%K9c7`eIPKT`e9w'
    '-T;dqp#bLRUZ15lW+{hrP4o;R#vl0>2n?U@vTO7+fQL?iXYqGe#I96KH+uFNM_^X3Tpdp^QCaNSfV=#?8kB~<VK3r4xZ$sKC'
    'pqqfOfUMq|(v}lLU@1qjpdg*xZMtsGQdLQ~gy86lM2>ol5<D)6{AUR91)4aiDeVX?lTjaSoncc8sD#M*b5_o8Oy(yH5O~t$o'
    '*;HVOJJ^7EN@I{@e-M25awAcY~w0-Ya*f)VGbmv8b#6YR?X{ORlB)r;euCRmLsxuwNODX9)EvEwd#%OmS5EJiF9~`lDsInXy'
    '*@@0hc>i!^U1sNU@OTJ4UZr<V7;4@O4fV{;pcbOwh>5Fam$o@$|@S!{$pcxWqM{Oz?Z{ajc}f*-o>?vE<>4Hv~U(9aECejlp'
    '0qx$s?E6~iXg>DH>EIQ|G+$JEjiF8b4&<zBF)ud~DoPal^GIZrXrT3{}5eyU|m>EMCzb#A>MSSCY0fUDy1PHHZ_+yZhEK~tJ'
    'Gk-z3S@O-hVQaxTg-&!?G@R?D!+RyTI{16aExGM8GZd@j9akg#X0x7+(&6cy%0!I`KAV`)<r>vAp`B#GJU&i>P8)kyi9b=Fi'
    '$_ilR+)sQprs8j;lOE?60eiTfYBGn!g3`n%F=Rfb^RQGQDLM_FRj283j^#NC|7vJ*UWyR(uMeD`nAstub|YVVuAwPMD??hyl'
    'avY6s%+NlP;mmVYKJ^zJ<(vnD{}EqJCKCD=^^>(%I6ua@luU82=l1}C3aRp)P!W7UgnkQONijW^}U%k4D-l4B#y^DHNK{f^z'
    '1DM#Ky)*ukly99*+0^3tBQUfePLnBK8Y54sQ3jRN}*V*Yikd|0EXR-u(yoC7?3V^+Vq^rEf50<{W93df~c0t*z$~H2mOm-Ml'
    'C+A2%69N9u>}chw<#`=8qKcq=ceejiq!q^;?;R)*t~<267DByqURha3=V_vzUWSVnN^&)J<jsLoR_7efD{n8Zz;CBHE#FE8`'
    '1mL<$mf5V4R+jW?{=g%kU@lx^%lu){GAMkXaKd4qH12*V8pZ9jTTgT4E!`U?*kHOH(^m}}X$Hz}7UhCRG=$QC2#l$~BU1{40'
    '^>smKn%H5nJArd8_Y0ea<=ZF3IKf%Z8!LgeO&@6lMiB)WX<XW<zfoA0T#0)+=`bS>lun0X7HjLs4cq{pYzj=pHEY9M1}_vVH'
    'HXGSrIHNnvHWnPSlVD)>iS$McStD}O$ffa1o@%rT3z}nxj;k<R#_<d7?P7-uE{vRItKH71G>c~FUn-Pq_dChSp|mN=lazikp'
    '2b%Z^+Nt92S)9`YsJ6i_kq6|8`-*0ZNEx53N382#z{vsK09-Enlkp53v2#Cj$5>)Ta+9Cc~P$Mee_PLy>z!p4}5hB51TaTdI'
    '+CKhL`*&2hRQ0-tH4i#xfBg3lg?6H0g6_P~simg}EsCt$s>do6z)wqhW$Idf~!-ioKGZ9-4~C>PnMZenU~z_g1JzoR1C>}}1'
    'SpyDk!+lI8_=mN+_^8RRAUJ9>iZxR5SVl$!0DTwXO@Q)ET^iH<i5CT=7{$VIn`wPS|nbc~Nhic7XN%pCj08COs1*THTdug3R'
    'G&*GXdHrt`5j}x{B<hvZH)KlU&pra4n6b!~7#HMGr|zWv&L9;MPf1|Qv^r<xMn;Qbk!BM?iF~K_{$~nZ_D=XZY<_Yb{?K<?6'
    'AhMWw^E||S&`gpvkWl2Pt>f#fw~zOEtwW=Qwb8^JZHOl!Lg)tR_&q++((az>LsIKyC|5}FW_vSfRE;}5m7Mbyj2$eoCO5bpN'
    'vYj8dWJ~%DS)%iH-v__7Ue6Pz#K^aBi@jnBHC3qH%P_W>jM|S!`@BdJggHO{d6LU@uk1c88{9$}4q=9U9g#{7=C_*qWV_E>L'
    'c@E-uL!Twvqcn<jRc>My3bVf|2CFDnQH5)fK&!v{6VRVLj@*AHb4)yHuG+jID=T8)$h-tYMTN*1CY+~LAT+-<IyoMT3UnXMh'
    'r;-3;cx};Yua^z>2jEZyb`Z6P}oqUj5wZNpK3l17(UDg<zn7T1wuV#jiz<bRAiNdh--T7rRfJ2x)_9O-SI)%ALaBsG7O$9;4'
    'w>rG)_xSnDQ>T9chXp{|$-w4t7CZLKvHBmFT*bOqU^hguMUyihx`(4>Qz3Z0K~F6|<1%xiYbSE8R%nAdH%CURB)wc>2>`^$u'
    '^xASJ$>6!E~!Q2)1RA;5QV+b3uFPV^Cz(iU;n0FXo9V3tKQjd-~!|Rlat#IM|K{5JVW;sHn&zk^kh#>1zuuWQa<UL^-W(bAN'
    'gL3GF9ItvDkzTXxA$Cj6MtgsV&#CoNK;SY9=I2o3*xY(dzm49cwMq*Uk?n7_PPZSNthOF*>`kq@uvGdGzI8JW^Hj!9-o9ya%'
    '^^{YdtUK1j4#0(i`3Yt8~SE(l^sArxP_LMdIV_5_H#8r73W>t092Er%<XsF@G}+Kj>?%mU<>zS^{U)rO5m1d9EwnX@11C{;u'
    'lIm;k$-rv43cw{3htG<q9xyF{|4jD{=PO+1oKk}hL`t7>FPuZ<K0b%x;4j56NbZ690pxA_yJq#W!41}ao<op7Z)7C@ybL6mY'
    'x!UceDElrB@SaNEzW<;|xp=tUXIhH}->Te|U|+10SVFrpzatFNl7e3v@ie{IAa#xe6Qt2?L;=?xegR!)SAWWT_SAHQb_ZM86'
    'B{DmZm~Z1E%);oCpj?KM#<WPRT6E6>%WA&($p$ZeGBzc{&8*z%L2_3n9~cW70cz~w0W_eVz-9odFkA#<?Zi4*kvf{MP9Pk-P'
    '?f%adr<gnDo+5prJI96?87IVu-Ut$>#%$=(&ShPCrYt(XuiDW8^M`Ky+I%S$%PT1VG|}=h8bC#AO-EY>%N4TP|VqbwtXIyoB'
    '9{XCFr}Tody6dP)ghIi01J4+at!AQ-(AV9+3Hz+dI^$U}U7_s!gvxbz3FUNlT{C-bdJSMS{qf^vY&_&uRj-7F!Q3g5o$+pl4'
    'zww&<xro1q#;n~?ofZzgH_V!uJg7TtifHOT;=}_KEsf9JF%<vAcuE|4nolge0`wz9JYX6o6|GCPgsbfnSE%1Op-<p6m*lF2Y'
    'apaXyP?od%3ki;O-%0T<h(FK0dZj*8P}1M<N!SdPBWUnhwft9?nwik2$r6C>M<lx*-!a$%L<5YVy@3;h{+x>#$0Zs4nBfAvN'
    'gmFCs3afH$wEr$U9cNj85DM!$h0@YO5u<n-OanWz)W94Xo1=O`f#^IyyJ~J?&&d5rI!q{OyuAmSi(ylnGvlm5@S67EFl6ETh'
    'a<EB(o|<9t&wjlX(63Yk}Eqor@-%<m9BYwur{qBx+7X3m$WL#lbD5!%R99Aak%)K)3y3`T#pZ$|9Jgtk0fGiXyjt+2snJ>9+'
    'M1w0eklvZ(la$XP%*VA-@9t?1IzP0!~M=1c7So?L;5PoK}m(k_hx`C^=?Q6gOsDVO{(<IFkL5S8=UrJ8Vra&fLpDz~%IiG2)'
    'z&rgQ62sPiz#NYvhZ~-&ZMdiJLw2?$LmE+LI0X;)mI-3&mCvR`krnU%br07TpUeNPw`w3|v&wI&JGYv#&o0QKLY5kr`c@1tf'
    '`+1uY$^Z^*aEaCm(qUFcqRKj|g6Le+K?=>MWR;Pj4K6<ro-IsI>nXKHQg(bF6WX;^rX?pYYfn)(i!4e5O*UDK%V=6fM(9SHE'
    'h(!ENY?=|{i&`QKft7Cj5VQdB6+>A7(l>IsoIgV;ev0+^D&7U3ahj(QCHEx)%yn*ZMohQIy9tL;8AvcUiPdl#^l>elLWMofX'
    ';+GorG^UmV5lL9Kfk4#E}E=14*So_694jN*6_9)TlU<2XmG?VQD(2sD$Jsk6-IUT3G7KD->c+6y*1(PO1psBSAhy6>Ha+Rb('
    'e%fB*mhz)jX}DIlv>00HM5n5Y2&wsC;lvBYQl0ssI200dcD'
)
DATA['g.pivots'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;b#<=E?oc)U}Qd}b-3|cBa5nY=ZY4)sIlNM1Q6c9lNu#nqdoMwn<;S7hs9!HBMe32p'
    'BNzO2w=DOLgx(WyS+Jr!qjVIvatYWTU18BfVvw&kbS}QTM2>UjD}ckQAq%w=2y==+MDilUKV^|MhyQQ1^NEJ%#Uv2>&(5G(5'
    'sp*WdjL2R19B99>sg&vRAl!`hB%rk&oRwIAxcTPDBXO=lym66#!0c?rhl)^r*578P`QJ^Q6$W)PrqSA3$qJVk}wM3sp4lR}X'
    '_boIY6g4y4kn0njw|`rjI?D(h#ps7b2H<>1xTXpnW`h){e6hs$q;Ic=jt8OYnWsxgp=mQFD(+FD;S`;-JO>m&_8cs*81nh;G'
    '{*ZHD6nf?NKEe&x}>kOvYbs@lu)PkHGU_(c_|6p@)Bb4mVjO2(4*=vSB_pTh<zi?Z-hfelC*_PP<DrsRr%$|opj0}gajzqfw'
    'oTCCEWpTdu$C*6F!7$NdTVPVZ1bUAh6eL-qo2DYvB4auy2jaMIV>=y=5)SN#?oT-e;xbV)bnvx)XUeDFRjRaL+)FC<vlPCE^'
    'ZULK?0o!IX@Fct?FlaL|1De*d(qG&U(MlG)EX`xlW@3el*+ca>GOPXu6IdlXS+2QQ<kYAzLbD&=|tN+5j?C@PN&H3Z}@*xnB'
    'ipB&~pzcsFczc-V~<`QEc)j8U{nF+N4-8MND(z9lBB!#LIb9*vAt!jj3ZXee~#_v)>9i0QaiKApU0NTA0;a@r5R&GAn|44R|'
    '_On4k@u$Dw3rQQmvqbD_T~STF$hlP?Wz|GSOY-ngreJeq>4ku2V6>S$qHf}dY3MKVRdRdV*5K8Q^0apk`up`GH)Up<`zC$r+'
    '6O~8vgwf*(8U#;+LE9w-22c5+&$9_)^89ZS2FJ9^;L)+V$ixa7~_?>!*wAIv9!#nC3c+Ri~ogWX3`;(~Z@|7R$dP9b=zX(Ku'
    '(r4dgP>lxSI}4c8pdD?fKQh|oDIMyLDI9-b#S^65U_UrIWBL*)T7!Z(G-(X=>dU**XaeT&?~AdAnN*DC@{cY7fWCc1jd8-Eh'
    '|ZX-vCa?zh9qdcD=UjIK?m5)_(YijwNDxVj_vi+L#w-G!CSAWb^cO`cFr`rr^}225OXFGSi%;c!7_OE`G7-*2x&vtLHnz3qc'
    '(Ww;mP5O{FAMe(*2!GB9m|J0URUHbL0p+J2O`T2lrP}WL;yBKmPmZ^~uo>63ID<!2F=^V$6N>sHFRNvHFr36j(w!(+b8SQMC'
    'pbM->)3gSD8vQNz6%0JZ@#v674G@7!-O#gZ%*%PNyVi2%FNU+P4>)QuamV(LD$D9YqK>$mvSIxpjelMWga+#%P7?hC8Lwesx'
    '^Sh_j6j$vuR5Y3nkJ!SHyg5YqWhWO9!YQSutuQ>+4%ayG@(ksX%lvJ7nMwc7M1a&O$#{eZxuDiIe-C5pDaVJu|)Bgfih=~N`'
    'Z4hg=eHltvGzo(=l2&cW8P$cR=<-$d`%s<0t7Fh7McH2F?QOM~$~I}5zxKeWv|`c1kBp)U*K~iGbWVbMOxF;z_=`?5o`4b4!'
    'ajIs4DgRo3@=s{lIWH7-Clsc9S{a&Rzc%_ynG9Wvt-EB;;ndlt^!kZ_u}0?)%Gv=t0$~jmb*juIkD=z4ytXCkyd3tS?L=)2k'
    'B)oW!MsjR~>Q=z#GKF%}hKa9dAus^`23wRo2u<Z6DS9%hHK{UtW^4AXQ(WIR(X163IP@SqeCBH79DZe=*9)T|gANh$kYDh3+'
    '4Z0NXBTG$rLYsl+sPL`15ppW~ru4tE&1MCQ=-63-(;?O{2=8^x@dX9)VhYyqf!@*D(^aKrvDRY-^_zoyWKE;JKqYYbl03A_u'
    '=X{5sBw;nYzm%`8Y-tzN+sZ5&*jn>2q4P{$wZPT9Usu>u^r=OlB4-<JoJR?M1RM1xAQ{^AW&Q!cP2+^iVf=UJSEA!MvhYm!q'
    'qT{@2@JsBZ#0hHg7gg}Mg6Ia8-S?2{3YY^IrEsg^bR3~4WD{t=>(T#pz&Zi(vUUADjht!(PDI3IdV5%M4oWLYRHBtX@SFYui'
    'R{!rxA)x*OL&nxle?0lSd#%enI%@8-V)pRFYYElzH$~Z%P_j#aJ%ntwfQ)&-kiZ->Sb*a2J%RZ)&lF+27<j_I-Zq?EOB!uYE'
    'No8E%XJ6-Z5AFg+<v>Gin^rqgMjPdi<+@;DeZx6_QR^w+O3$ZglyW_P?tEx~~WYbU6;T=I(9DkewjZTl?Ez9j?_cZWOd4_t-'
    '1yl|PXz3~8wefLpn_v5#Hhi?AwcA0dt#)LVd6Ta-CU?DboFx$(N4u$r=a`SilRh&!E0IPNL=wZ+j<2Agf{`vxfJOC{}QdlCF'
    '4(pL1cnqQOOUKAjlcHE6e%swd8PB!XZDLhHm=%M~f-44j&e>KRmDcW&oJoazZq7-XZ18ZQ1N6OIAc1FVqybIjq+x^L4&PzaQ'
    'VGtq@c#%D!tPDHM;??hzH~WkW1l&p_G>m|oEuJowZk;|S2WXTqms()1T;QVww+xTIgP(;phw5%b5N5ZD?P5|b588+BCC3r3y'
    'g3Oo+|2lLN|#sC%bYW=bJyqc`5nm92~)GC4FHO=bZ5dkpJIU!s0m7uuB=Ppw4U`*X#P-F#XaSt!Xi|L-L-7{akkp$^<~%>H@'
    '?X0V2~0r!WR+6D0R2Am^!V2iS4D4oMMP+Nt8f-?;^GQq4u16Heo__2WVf*i@vY|C6$hbi-5&!$sfbDz>=RKL4$>4O46y!vP<'
    'LG_7t1m(m*$gg(w#CQC%coja>Lh$&vH1CP1~){#*QGz{Hc?*xUhaZZ6KVr*~<^@LF60E>2G)BFxk}j&xe+RSqStuj-AAP;3v'
    '2bhZ<d^A-W%O^1AgwR3cDvu7IOHf<wHY>+_g%$3X=jQkey8J1(IjcO}=nIUNxM?kTA-OlIWY!w?lVERx&&dfePMoD*?I%z|`'
    'vT)*)16+_<|ER{~8>rlbxtSs`^N~yuHK<HKxDMR#MnKnzfLK5SYfCUOa4eWo5<4Of*gDaa*inJ3?7<^d0v8v>^9K2ff3oZd$'
    'ev(2zYfm`2l>3dob}i`bZ@?UfnLPJi!I7ClHMBRz7$><SacG`;41s(6kxWTI}BPekP(M9^idXH{;nOSQ*Lv-a~0wBWh1Ya<r'
    'VC&v@~2LbUoI4r4FeuAC%L2>G-Sv)~(JX_!UHq$~y7Vqs^M$PH4a!=$ESuDdFV1U?qQXT+)Zi=di#{7Xv?OL%RfxuVGs2;GK'
    'vp5wGCL8*eVnNdl}q_!5E<>0%5Q29XzM-u|*<`D9*26P*uXQ$YaEMf;s{q1xvA_%QmwZ>2r<1JDl+F%V&0zGp}=F9PXG52=Z'
    'wa$*mI_97`Vd|`qFk#lj79Nz9t@^cwbdXx~^Y9)SGblDJ1NNvicDFjV%McoUD0}$_PbuipWsftwMcM8fWJt}=!!=Ij$;q~MH'
    'RS+)tS*x}?Cu04fe$nqs*CEDT!NXq*&eCc8h(t|$9yp5V^Qz>v5~s_SMAipjR$yuAQ}aJDn!S60&_X-NxI0yXr+|lxdt&+Z%'
    '?2!EBAJU4Fjh3Y^tM}AF<nEf5Ojme7Dgz6J|1C7UM&-cn4t+Ru2Y9z$PZ0#eCVBMMOS$a9cRSn08~u>i00U8nMsxuJu_>r55'
    '}Mc^Ff6cJdhaHL9=VAoO1i|#ED6oyY!ZLF2h0~styuzf(p2bEvCNvE5Ex$)?xnJgK=<uv3|k;d~wR%%w=XdW(s!W<3<n-#zv'
    'gNdHSR<Y$!(Yf6;Gd6Qz3+=x7F7Hl%%+mWPhKj4oa^OxUFNCB_U(WVD_^)GEYL;bwXim`C1QeF28CoXW)`+CTi$&sQ;UAKN_'
    '2tj3t>hT7&Sks>xR;!v{E-EBJoI|vi!0Y&mApz#A&)8?s<XY1~^#Z~Ir#er?>6zVRq)Dz+drbE-=-d(FOhDe+5-MB9;g5+4Z'
    'Kmp4v^bwQXDQoc2FV5HFUm0{K_SyLkaJFAM-|)c2k~R~B$luC(SqDc$mGK<#|6tSw280=0oOit#k$~hQ(T?@q4#eZhH<~QVQ'
    'LcbnzteHVsL7c!*#38G?z84;f}`FK@57{*vniO1*Pr~4WguU=Sq8y$4sc3`{It~)5kFzIF$?W$O>`%}e__;nYh10)*@ERrva'
    '833+cQPLMarrr^(h0UOjN6#CSmUqRg#R?j;L=^mRH6A_pED5jM1Hw6mY`|a#=w{+m|ZAO#WX#2!Z4KOj&h;7suxz=#TrCF9>'
    '+%aAaUHWZ{Y*7hYr+C@Uk;`yH2%*%hnk*#?7!i=T0-eEeM**Q>-m|Bl07!x+z$bf6k{2tg#?xG!%^gW}#e@=L!eKx59$y#^6'
    '-R%WAAGm@Ojs4S`!>*j{3?$j>QXlr1;?~ZkIIkU^pMMdN4-d%OBXq4gE&{IMZaRnCUFc!T0mJD^CJ=Qd+X*~-gn8eMa;pm(k'
    'Pwgk#fM|zaqP%bJMCrT@<np^E>esn+w_(Ln1amYFx3!|d4d4u4c>SY(da$-_$<HaeKBI}c3~cHiKYd?hGu5l%3xLC47lp;2v'
    'h$kR^+ICSN)@L+(SB6a;uYWr1%#Os%27TzZS?k+YE~E$T)Pw3lDj%erA>`%yW!jrqob<P4?bc{#MPp*B-3}Me<G#sz{_f!qF'
    'VYJSg9@MK&#EIrt-OgTz(J)&Xr`(0&-`p(Pemdf1}5>USDXN!gcD-(EqIUZ|&mD$~}r@zqpJK=}<}!axZ@(Jx}2w7*5()xP0'
    '~ouD$SGWhX6OwANa@xmGlR2$-NbCVxuX{JE|8oo4_>!<QXlspHJ;EQSBq)WAxHaDnCnlvvEeGiLKGmN8Ji@$`pcbLbZzu%HO'
    'oH}QEBCvNh(>lzZzqqVgDlPE_9E1Wo{O&Cf%H>Kj#VKU5B;G9T1J)5%ZmKHj~`9^g2V*EnnJygs=#WwG)&WJRLz!`GdF$b{H'
    'A_h}n8qF-=;!1$F(?}3DKQ1#%7d#ZOSf3$qnXLF*JAtDK0e_XTwY%)2T9Lz<O;^`qeeI2ClZhpM@^SY+$Na%`xekz9Df(?Y9'
    'zBo^EIZ7lJW;NmBly`>-}mF(XKS0RB5LA7n9;Ka^*hRvUlmd8hR>0PIS{4aSoFi`u3yXP3Gz#%qA6NHR+r&SAYLg{!nniZoA'
    '!z##|1jhGJ%L^M8t(v`=(mpl8^{DJ1in44D$i1VAbm|J<_Q-i5%*dF)Hu9E=z7WplW0J%n$Lezv^Ja#V1A5A|a8mRGw0l`?g'
    'w5?lmp?LXWQd)tmT<^#JSMs`eB*yp<v(_;dq`_Xu1WWk5001(JL4GEAo+0@t6DCnce4p~L6^W6&J>J+LGLQP#7sAhX0DBVA`'
    '!eX=rt8bX2S!sV7DR3&Ngt(jO%T_){f15*|N4oCtXo8`7MitJ*D5i+SMcR_1+<@wh%H5$H%m`TLzM7sU|pZlgBGfDC4rSiPM'
    't-gtxKmZC&TLHw_FIlZY%!vkx_>qReekRfDWtX~B8VxsFI`2kACSR2|BNk31!gSg#tK^0CAp37md~Nr{Q;j{KFLu5*LXPjfE'
    '#4POinzaDL{eM{U%14Q@~X~}Hc(o3llW=mk6?lm9)Cob84T{~W#-$SqAGXLRH1T?W6aT#>iU4qQSX+OmC+Wvra}ol+r_^Hb='
    '%!id!fx5wT3U2nUcMc3UAU^2cXhF<+&T=_UoRFwe{py1(_7|WDT+*vOi%`?_nk*stUBRnqrV^i5c4nYH%lV6-C<#CwM(-#S~'
    '=%U&kTeA@FaE=K$^2GYgx#8#}2N&(Cq{k>QP%h7ymB1d&MkulmpYe7%r=oo&oB-jp@1%bM$I@w(s7b@d8ca7jw#Gjq`yT5D2'
    'S@4^w(EP#fN_G8ScNor6*9Ie7~?nA^U<lb7e6?F2mM`yb|OH~~GuXI<YkBU^bLZMrGbpC*i_p=Auv9`@oz_~2rG<vT-PS*{w'
    'JfN`7N@MA(3+y%sbh^}61*sN+>V~Ov{es~?B_c#*Xy|QSYbu*FFw&fRaiw*-t?t80(^fn<1^0H)Dw{saQ1LC<oy(02jN=AqB'
    'qU{?5^%G|-)1kS7oTB(X$hpju7vB1>xR-c$=>U7-!YdZtl*ID0txf%9Pv3ul$ZKfZ%7fQlqPpKO08p~SC2N;tEjNENcb;o)i'
    ';>U4f#P!DUddH0AOm<Kin=T2Li^>i8|gPRFleM4Nb(CwEm{wj#dY<TxlyW<9fZ*v@&$%%nkfsr9P=Y-Pd*HyV2^T^zW957Xt'
    '#mIE8J*BbwD(60Di)yzM-9FkK$QFv!^mu0e>UDK42@td<or)x<~C56n<RhZ~{2*w622zU8JYW+C(%+Xuwk8Ra(;KVcvcNc}6'
    'GLYUWj`oPqGn<AE`0w438d4ZIiW*|^v<AlsMvzw8!9>_EX!$@?<Ja6einYVVO0(cwP4NMh`;X_PwO!6z8d7w5y`taCcOhmbE'
    'TNvlA(oR26$;olUv_y@cPWoCj(ZZDHXl|NsT7&c94*1N~$k}a|@uXj-s>av|4CZks;1GTyV1kk?h#>bp|78?KY-7X@6uB$XE'
    'Fky%tJsiPF=kE{c2JKWs@#G|JT7a0-JK92VO-#fJZd-M_{Il@?_HS-(}TVPN;PLsDEgi}?1Lf>+*blSeYSB%DB+G#_K2)<aA'
    'sO1gBd>^NNU1f2`|<ef7xghd|c@z0kVvMtFEF-t_9XaPBi9S-h&1OmQpcEl`TkiU(y_6Zlzho=@l%PtVZ9RF(2NBd41j~I!@'
    'y6SQ@Clt4&VFVc{0eNbZ3W>bytK-FF0AO<ZDgdH%qXipB1Ck-?XCDSvLcD8X0}rISjfM2Fs9Jj=q=4d@+_7L2s5-R#&ZBS#r'
    'W1=}~ynlh~CugGi)vML<R$kF;t*lC5ji3w}oJ0#h>DpxS>anPznO^kw3SItZfO>Ys)mu&T=fr}PSRorB&+zk8Ne%*qUXsG~('
    'WBJ3LaftOCuq0{OVldM181Mlf5-uwb%xs2RT9M>29^4iQY0Z|-bR``i<GDnAE7vp(aFBl_;R&hD4;0O|<$3L=VXl~aqIz;_0'
    'AqlP!M%JbdNKOZV=2RQjksrKyTqrrHq0daFit}<EdoBUNL6`qdn~fb(RX1*vkaj6uKQ<JjZ6teM11V$%|-wQ*Ayk6##wBPdO'
    '0KXIH0<YULB3N>7$5H6qPOJB{pSH8L+c;TRVUW_7EPp9y<Y9?*o(kXZ{G9h?GQLh(iPV(1SIZ!xg;lr%Jt|+%Qo5_d889gUu'
    '6<3XOybB9OPWB5OOf4$f&10t8caH<YVeW|N{GM`1Lw(=kN0FBI$yJ6ra(jkAAgsRb?CyGrDe{scGO9t{~2%pmmX6#t@sL5=4'
    '5ZWbp4iU4ZG>hx_7LTM8l@IQoprQ-})5ZIUcN(3ywiX!)2or+uKmTat(@S9uT2a{PUwiKl;G==DPff6ZIl?nO;ksC0nd~jMx'
    'uAEo^soyO^h1KbIeft`kWGn69#RVzvcvpNVQsnmjJVO(~5a=lOLZd0R^C%iFq{fOHZmiD^<tauS<$~i$C6Br8JlwKJwG0-bf'
    'roceY(o=_KmNvs;fTEFqM#8cF&?uv^gx~zandosl`J)Q3o6j#!bf-(KiMFK8X1bvAF8gK_<s<H(dOA|;%dG>?-{s?u~DhU^h'
    'vPVLcHazWtdp&MJe<Q3y0LIuZ}TvBHsaAgU7{^x%?G6BWA&ndUOx=nCaPDrLi!x6V<F*a2Ml^4W#GQ=w*P%`W3I>BEjQsF>@'
    'dq1U}ro+zUU)Wz|%=shq0}a@61qiGNn`6b@R><kaD;rvoKtbb-#OI;%?A9`ZhBl-GwvJP)VtT0Z(C5IX-FKN~1NtvL#*?Y*e'
    '~RszPknJ)YMt_z4vCHT+&dxH9x4oFtx?qWOTX45<tulxrKxo;6%t&+4kA2BJeINvTur|g;%k|t9p&YpgxMnM6>$gU=m2D8YC'
    'MnRs<yGzv`6a_MttSmR=Zsoeg7UKA_iW!+X7Y<HFHui7`x*gPIzGibz8&tMnc8W-!6SpaV5GCzJ@#f>%#b()@us)bJh+Ih}z'
    'Z#~x$Q-V_#!(qAC+ek=F8Yx)0C*{zW{d4tNi8JSh4Vs5_EFu{sR_a508-cGI{jF#08IOH(-^WrpGSi30XG3DnQhn-N|(S8X3'
    'Mhjb$Q1P{k<GD@fxRg{^-4z_#c7pe((WDs!=+*wt63G9z|ihL-gk125g~sO>Q?o>dMYBj(Z&cP&$%HRFA$7k!1j4^gjrw3Zy'
    'Js`R_2|0q!FrOXbN3!H?Er?cJa_`O2V&d7|59ilcR#+3MyCk}{e@GdFh3(+juv?ZnW|u8+YQApL(1&I%>r$Gc5X4b2D8_Gz$'
    'zL4>h9P;Yx7uyrTlb6Cs|!F?v^O#|ABR^7~BA4@6z`AI~`ieZa!>^tbS1H}zRp5VT~<SGedt~EC}oWUclJeB};JKCy*jUgQm'
    's8xCJwQNX5#g%2b9{Q{Dg;k}b?9#Z^BTd&`23X9oJ_|PkqW^$rQ3vr_dbpDO8=(CKY|5X0l-%2Na%TBU;SrSQ7o>}UHpUDO1'
    '#|+$a4`vHjXXSwE@1TH_FAK$yj0YL34!mheDsDoOzak$BS1G)a6+rlNFVt9;9dVmX8y1QX?D90c%iUnMOU_6+b<4C0`EmHVW'
    '|<^9S;D_meo9O86%>-tf5VD!3%9$Gf8`XJOBqY2=#QeI%lCoE)HMKsTdt!qBfP>MpQ8VVvaw~LE4&E7KV*4Oy=bXOTjH1mI*'
    'Fq9A`S9?uM{2pNZUa+u!<Qk3##ne`f!+z%;P~=WLF3%4;=`r{ZfIvG_MZ75@N^&`Ahri_#nNU^7U8n$iBJXu_s{Z83@oNSzN'
    '<a-@?AH~dQ6K^DHGO5#%ii_|Wxh~OCHU_1w40vuI9PDz~0ld>lkdLUwF+1|iQWR*wXxu%!O6#2S`UW+T2vdCp~{gL!9pMF*Y'
    '^VYgIwO8b_UAo(IV2v+3rkz>G&?(N;UDo0qyK4pHb9FrLv0@KqKQGW+bftWpa$$e6hR5qBQJNlg&j9|4OLV;npm$>H1(B)gE'
    '{!1|Pn^Juk~32B$*gQux{X*eaqVEk7Uf(`g-^?St%dI&qNE;O6RF*Rmcmxu!#Y+}A1-YG>;`RG{p+%3Ap}JZu_ytb#}17^;P'
    'LH5PM5c&VSp+hts5N$St4&V7+ip;1omdcJG9Me)LUCmReHea{Zc)cXWpSW*`97xNczXGAK!=ME-*G2@<qizg{OTHi69YpWCc'
    '3T;j)4aIMf-I%1IbN7xWscuA1+~LfV}-|6oZM?`4h^rNBYabi}0eAh$6f>|{t6`}!WY%m?+_3!gH)&eKUH2>63t5>6+H60QN'
    'StEB`L3V|0%k^n}MC4lEL+gsq`(u&Vj-ChlOJ{F%Qe~YTi`CP&lpHn7@foGX9)=JkV*tX_@;uXIWXoW2&lcz$?S*Zp(Mv8vy'
    'sf{uDDV(o%Lz&K@h4)N~=YJzz@hJB^))2Z7?j%ulb*&r-!%h1Eas>99s7+%S6u%d7_9MY`e8h6Rbyhaz9wXwfnF|eW|LD4_c'
    '&*MI;A?U>_cD@YR$QI7irl%Z3PsG1&nz+>_bgLejx$gAgX5LGt((=%V{TtmSvCC+)x)8CYpt8vQ3Q?qQKm(aIKqkM@OQY(sJ'
    'OeD*PG$2bi)y%ze0~`tUa-V*Yz}oM0@Xv3)8)Eg(`4Gr>zF98GmK@(t*bSNxN7)_wRJ4mI<?*=S_Fz2`^R+7(`xD>Mj3e2C1'
    '>GuW`C+Mnaa#cgs4ISEQUq04I4agrC&RtAOZ4K%Xx^8i3?F6?(496K=45AZ0C1gvUmrH>ArxVgmBQv-v?T+)rhMTT@vv2Kvz'
    '1#;8!Nu}F;2S+<L7r`1p6lMxK{OyrYLVb93EAYZ`he7>6)t=P~5QenEn)xpSQgD+d&!+E92Q<r_zD?ON~v?4&n$WQg9Cf?xK'
    'QBtm3?FR=uH71pu(@unn_C2cSIC=D<1mp>?htwPxcz4FSxeV9S6kd<eGF>@<)E1l!$y4{~B`qIkPPgT9%YdZPOv-O@CQy<C?'
    'DAuc8SfD&*qDNIL;C?_QJ3<k|3Hk97G^+dIvcMU4Ay-!jf|NwyV$k+>2#B-14n6PKJV|_F!J~~+EZ!eh0{nooOksu{G_cDtt'
    'KAD#S{7Tlg{1<581j-b`zE(=rjmVnOll(1VXpAX#5+Q(2iFFh&Yu7axTGe@oMmt1%y2kdmvBQ*gv$vwVJ1XHToW0HjDYwns9'
    '%<o>u-g_n4w-_WX;{mts~5spQMp&z(DJRkV`+d^EK9KEY5C%-Po3USIHlZbT~>E7)p>dLolm!l}{1TOX2p{+c9tHzdo4Y;qE'
    ';J&thh!2oEciOaQskE2yDV$(R?ndS8ZlTsJBD5A@&V!sE2eGQV>Qn)K#c)=#%tH51u3Lg0mqM3b_)p>fcn0wMqGP9hWgqqf2'
    '0O)h~0)@&EbbtGTA-dDCTbCGN3_!SR(e}%Enpy0kOixAk%`5g}ttx2Q48>|W<?Bs;KwMz%CPki;5kOJp8L0RkGz*M`<3DiAa'
    '|zFK#Qg-@{XBp4P#h1+8Z?jHx_==nBP0O9)eBsK3!giecU=H>j8Su3*Q*^oGrdcoza}j4cE54Kc%{IONY?upXk>j*Yi_2YSz'
    'dP6ekr@r83684|3B<`4@3#pm-<5dg}(EbQf>cF9g3<fW#m@s5VxE*_B=@HiA>NWyFzQ>fUp?>RbAZo&k1!BI`kk<OKnFng+C'
    '1iXYNx(7a}!i>>2<X0t^t%HP<5MMNr^2Lp+2wE4Sq)?k4B2jA3DP*BkdraBnV6l|NjnUJ?lAq#1ye1b7w>m`j(54Dkc&ws)b'
    '?W=|wu*UM;5Vi{F?s9g7SmZx%F-W?9#P^WF;$Mm>DbgFE}9BH~Gjb6jq%t8rqXo+Z!2!yrO3lrDowdAO(v2gI9S_GQIaa3a#'
    '{7D4obXlYjLmydPq0J~D$aVL-1B0`IT2B8&8+~-_Y#Dm|U)ldvV0{Y=>)wqOe3q2WiQnHkyvj?5_p;0E+Kk!#_2qQbbTgd1u'
    'S~99t`}VFUEH7|s{v@wntDKwR_Ki0K8#zgG*K!nrfUR$#!Z$;r|VGT_=$VS9w=g=)b$cIS=oASsB@M-3MNS-nL4yO2!oGluK'
    '%SCl<cPKk4B+~tU@fCq8d0QN6_Y8fx@n}R|?4SnJS|aFHDcUn4qNI++#+4t%jn24F%Qf%t^{$TL49YdX6!TLUPBTzrLV>ao_'
    '7DdI>T3gS_rSJXVk<SJTj3`eVh81a6&n0Exs>=}HNeX-od_nhfjYNa&9MNN+K*P-ZNeXG!<3GrtV1KEpF+ebOff(Zt&UD}Ut'
    'nLc0B1+uxx}mc^b@a#_qTUw+Pl@V^m5R3N(*aJ};)pIk_5s*lF!pnPnhny{v9bIe3K%1X_sJ!9S`JXobYV{RtRCFMrOos?}}'
    '$GFQ>dTYixu*t<JcER?GI5$$jq{<PX)cfX(&_iq2OE@S#2{)^~!6OT&;u71xyN3i<`9BWHLnGizdGnF8(+qZEi0<m9rG`96('
    'H=m3a-CumBN@mmz)5dHN*i!6eQ|$J6`dniyNZph$9+Z{Ql0tm&;OlqZW?w3%|B_WVi;tC+c+RrO<i`3r#y9%*a1FG!|L`Hit'
    '5z&<9++sOgE)g2c%bNysP5LTyc-~kO$g3P3$ft;Lg!Kck-_mtrZ=vJQyXYPXK~)i_h5;DS8?WG+!q)fWCeRSY>p-%$|DTQj9'
    'uw=@Y^%BH28&s@x4xV=kVzL|z&vJU88fF$QhrgTtw2mzB{gI?6l=*lKlgy5g6Q0Kkimr76>}GmSxM@B-C(#i9i#Ypa-@D5F('
    '2I1KgkG0cvZ{imfjB&A@i)1FZhTta=VhlucEwxcbFp{nn=em2Il#a#Kf^})dJSvYEL(iI310C-5$(_ly}{a&X&>!TDv)i+_q'
    'vfvWdcn%s<ZmVFbn7ghV{d&6>zzT-k$;yc_k5ybrB!C=&K+|N&G4B#jczZ92#NHuc_N5wv$7OU0PE9D0n8M*y$GUSBys-FER'
    '}9V+g!oS$mVA%xO9lMZza0wCT!r;+Iu}jSh@H15T`=0(Yq2CV9t+o3lW$#t@FYpXW$7s{ysS95{K#qKLB53!7S_c@%pH$1Sz'
    ')-!*kA~DdA>eh;**z41CRx<#AX8ShFsugXwrcK)4Z{>^*k)08I#pWqJ2~3f#DHB25qr49m<F^!7M+4+Pvo<`&d=Kn6_V2ine'
    'e-=s}-f6+0OP-Ci9LfuZAnS0)y?V`)BLvN6dTc6303x;jpHU}v{QZM@yJ9YD%i%H-#&i*ij1i;@12#%QY*!1NmWrN*Y-b@cu'
    'S-)hK3HN8ut*DJ;~QV6TL)7&?w-4r4Jg=j=ELWe@N{3WA)#JWdbTA`!aHg9R+^7|py81pc5z3Q4$+&z6T(AONC<t68cx++~f'
    'KR&LgKR`bQeZ&LybI8nr>^K++S;dex{vAIV$T;Ae;qZ|XtXGX@LCUB+jBUB_vA-b9oN0-JFOZXxHIyAsh6;qp`-X*cwp}F_g'
    '6r>XH}jYgr82FlZW5>B@3A<NRt`ZY+}dLIc&1{QwFL;83qH7VpeQ4BX2zxK7`cQ-d0rmew_B_A-Ptz#<TI8yI(Ol>m=!KX$@'
    ';|iERyCEb2&8uZ<EC8Pj^Bf=l{Ma1j|Fh)r^Q!I3!%AFIQlO23+>#CSY|60t|G7#tex1Ruu_$8h&W&&<D1O7%COYfTX#8-|y'
    '2l9E*lj>hzZ_i^SBS1L&A1I8!0tIn!rDTr+Ogjgr5tewe=Bw%@AU$l|-)^`eD&C8nwRCm-4Rc&cc=Smd4XY0K?<!O%~2*WSD'
    'U@Y6miuBQM#buNmEB@M<3A8gs$(g_~H<p!=S(L7JdlZ|G=I@A>Gvhhq@(DCQ7FP`c@_9>Zd42O(WLx&apS7@far<<$Bf-wxh'
    'wT2*V7)GARWb{8)FnTqZKa{Sd{rWUyTM_dBNTXot-KGrzYWLtYPC*?>l?~&TTlm`|#o6<L({U=6ebLp#ggv7f0PdhsMh~kz-'
    'qkvW$na<|fw^c|rIZ8OFJYV8@)kNSYN3vogC&a*K{Pf&?6ePX6y={g8u!J`m)lNA;ScLJP3Ho3-mMHgl2R!o7};*8od!~eW$'
    '0oah$7t`A7RcT;Cun!n2uJZcu2P4XQ)Ys!x;x=rh474#5T48;|Xv(<?tn)f<9YLOMgJ5?aOIZ!~A`#4S)D=nn6#iYy>Gc#8='
    'Tlou6@WHD#Te^Azxnh2txwO){Zgy2iX+m6NP3n2Wen&9;5J#Qjt}G2`AeZ97sYvWQHC@H;koz$R&&3UtB(@6?+Ey6vv^-QmV'
    '+v7Nb}+$gs#9^1|vm-fq<+8farIo?>=<JfP%=rYjI`}c4%tnDpI?;W)i`?2_C&PnDm+xOH&N$t492}N*f-||W~gq1Aq3_;RG'
    '-bpS1PPnmhaUN&9{P90t_;5hKJ7Yp1reuc(-$Eexac&rXnHVf}U;!OZsJ7p%T$WpG#yRa6;KK~G5%QH0@Be`%hbQalD~97#C'
    '7vh+l%vHmM(|}yVS(9XcX0jZcdiE{D|o+xk?#28m9lK*)553TnsN`PVP9=JCq=@u%+tyH|4+g*Hn!9-bzNB-n>{>g8oV=LXD'
    't?-(Jn!>5<|r@mf2i%EU~$WL<iW3D%7uu=*V=!#~s-{#K)K|^4?s}xbw&2<*25$nNxFe5}9c#DaZ_pRe3@o5;qb@^fg}xy|E'
    'RclWX7jV%iUqo+X9X<1Hirc8v|6Rm4v8Kdo)&8j{G+YSn11Uu7R~bWU&wMm;(JUo?lL{G6Ud|EC+$^gK&9R(J(%iBn~YGn(D'
    'oMh#JBc1PSX!r**J)>yfV8}ij*Dt%5!yLiGfU%N;BxN~}8q56BJFmeC+aj5FjImaXtN9#)dw?kglCV^T@=w9pG{f();WALiu'
    'oUe+*=Z3KQbS3~IlUWJDbvB+x1YS>Eip!4gyDPS$z>0<EQzC?cKx#{V{(kxt(70M3PD^jvdOMN(i9|C@ohxB`#CF$so)_6+a'
    'X9`jYnJ}q#0n$zhtpzDW+@l;W<NdzaeL`C<N+QkHHR#EIa$*meyxmAPtuq@FyfG^^3Y7N)WnP!wl@dXUn2eknqpEifUM1n=x'
    'Xs9_e>jm-o{3snCQ9LO+7TRbB}Gl0Mc7Xkp(0y2Mg}$%i8EGHbk>`y$k;FB$|~}IVZ!^sHr)Ns^ynMXV9-x<~Bx#dOT7VV}u'
    'ZgGB33ZJl@Zpkc_qM{nsS?RkY2h=g4%(XFFa9F4x4Lgm8P;!XP3XJhc$+7@RR^l=S#={)L|-M>2UDWLKYe`KdB%<PS=Lmpm5'
    '^mTiHmnXvhx-nM_S&6GTzNM<~(SC(6ACQ^fQVIly=u<28q6{)uK)60V+(oy^R=d)^^0VeeUypTcNIBDP;1b0H31Jg*eR|pS;'
    'wkhj7XoN*7k!ILGb5#RuLv4`ygXnhZrbq`2&2=|YL<<KaXe(2?eew#DcnaL6-pE7Kbi<zvTUGL7ywxiyjt*1X6@0OZ@g&?O#'
    '{TCg-8%DeuEP>y5?v6@i-p`(0uOBqc0$L>9AiOKRJ{d5PO#UQ9S}9`nACm5OXc@nFNakxI@6K<1TT2v{b;&Eg{Z>}S$!>|Jb'
    '1gGkGu`R?jPBA+DLGT;>zOZ-QKDQpET2-C5Zdfs=3zMu#`l1Jcf7KZB8qvDL7v{CK;2jL`f)9`zm6Q0{tqd?|vGXkJ*mRVJ0'
    'eQu0jJ@ZLMijfDo%M^~B@V&M#ibn2BbB+OlTO58c+$I%f%RM#3B<c1RUpY3P@f{@<a)2`awYA6hfFn+zub9GftwVOX)%w|yO'
    '!SWAsqVzR$+=Od4tLwZnlxn}m7wcA;}v)c8u@-5YppU44~28o~<9gH5uxqH8Mq6~Vvd$)1SZIzeQ1vFJqnA<i)!+COkPXh5n'
    'KgmZ>8pAUGdKZ}5W#3j>g&HcI@<vFSw=1%ycr_f5W%Q<t?X1VAYe!#fnECD(csKo^w4;OS8WIV`Y48+|<7U~8ctJWnKvTc+O'
    '~kH7JOs7evU9tHEvomW=8)=W({<lZhK|bFx4+Ba7`9>*TFKrnmeL%Ip-L?BQgxctcuH@Orh+STEY2_=)6T===>^Zt%0NqGE}'
    '_^wdaSoQ{-_?IyVh>?I7x$!T0p64;+^h-1>22*bXGvM?))9_y~|pXj#XYeRw1ry9|Hk#5s<jlQ-dX7zMno77!^Je$`#_mkL`'
    'e&E{9i}=4l*|Ei>9i>*E2d1f=-K3xk3Zs%m1+1J3noPY;bz5c+IHZvhOlV}=k5rXVh3OAK=Irs=)os>4j4peuW&?Jcw!1M{S'
    'iyR`u-!|WA543x8znWrV*L^AJfN-&xr0H|HeP%-zYyT)_J1xNT4;}FYY$%**|F#>hjJcMMh>>ZZ->g!A*^(rqE)h<Nga?ZpF'
    '$P+B@*+M)(-?&|!CPOm1dDLMZ(@Y4o+E1%IVwU8cWx*T30vV3frt|i<=x~{ZGt}^VVMBVUEz7psP6w|yW?5PZm#Du0rpwx+i'
    'P&BH(oXiv@Q<0x<we3jf?9(FoyK>C6yMa7(b*6J`1w~yZ%@KPTKr-gC%zR|0}FTJN3#jv%5vTbb~`^E1W32ILSb(GHv2m9Vm'
    'jxR_dH;&;L!Lw)x`?Vd>JGBq$OONzzYre84CpUpX6}CTbmR1KqQz1!^blMa8nM*O8Su7G!~xSz07O^TGHoZ@PBe5-pOlmf%F'
    '+%t6Hi@$uw#-_FvqureoTxyVuyYTy8?aT>qp)v*-p8;jVz2>djJzno!d4sa!Ms5)~RZsA6u5YXdo}Bgeqh{Bl8A+Wbl-d;@?'
    'FG9Zw~t*Y1SoR89sE=^$Z$OGZpIu*V6K2=B|+vJ65ofq}0zLYCL{H{sA*00D29;ArZD}>z{LUbv)Ca2+=Sq5;8p~-I%9Qu~V'
    'aJ%L(Uo>m~I}ZdgzfDN*bUP4!P5?Ct*y;s9cd4^o>`Xeo7@B7K1W@ScN)r)zNe6ui59ahk(BNC$<wct2c+bOm{Ru$;nxx`tf'
    'ww`TlQu{$6cecmdKQrPM<QYz1O-(02k+W<i78(@7g&cDhs|>(@^I;`51`A8*SNCRH&qrng30D3&7=D?jfwBl0ep*MwC{y!q$'
    'K@*q2JkPiNt7r6)ei<><q%#9svzUY>>xr`3VJ}C~SmmYrX!CW=Mwb!|o#O2|e!9Pa*K>-p^)i$GqZB%-EXsQ)@=kY|SZ>KIG'
    'k0k^rd1G=utYX0b^8o3%`$(0><Yc2F7ozbtW|g!i?5ziU^>Jg=W1`oGZpP(BU_l{Jhr;erf&Mnv#JPtUZP#0@bunk6qdT{+e'
    'pJ`$L75~dAMD0ArP6y)f)pc1*&@5D4*KZ^})A@E#IURIIcNZQE@CFLcldg@R1V_6Z2XwaChIzbK0USk8M+VAfWqh?+eVKc5M'
    '#;>@JwCcbWC!lquQqcb9`Wm6aecP`>+Q?IpOyPxw<hnPUM@i+!Ib1JWgHip7H=1I_7AGbCtCmX|fP%L>fs$y7Dhkbk+ZX$}U'
    '*#2T*RQ-%7A>{y6u}d>2*6qN{DO90U1o_e=EW_X$I7;$jzjSb8tFCovqe+#?DAY<f(aBT1k<Db8zK`tYPct=p+XmS&1d-tmN'
    'HejtzJp8?PZVfhSWg7DsIH1jp>q8;o`7nV%aOGe%dI5DY8Yrb3*e(EICCw<Af(GDtd{&yGXp(Zv$VYJopDc(S{3CZ*oFI!p='
    'oA8dPkV3=fRZ%PdZ2*YtybT^c64XW8%k>Cd>c?Ku$!t(m28!I<gcz3&(R^ulH8u!{YVunOa%^)Ic%5QyZfOi|in3LjA&ZP)t'
    'cBp&$@;S{}TW#uD4ngMI}90gmJg<B0GDcc(V%_+2#;JL(|@HJoq^RwD%o#kvw<X*o)%TXTxMQ-kKF`TczhXcsaAn>hcf)>u|'
    '-#Xs!m4tzF;cSby&~abKrzdPnZk5l(P-)4@CGv(oLbq8oFK9{JPj_Da5rZ^F=EA_z3Q!v7@IPKmfe(S<$KQnEb4xlFr=E11Z'
    'OwGuHvZ}Nm4_x1?RTSCI3Z^2>+h`nQdAd2T4d4U0Ej&NiWoGpvHt4h6>T{x^h`O+{>!_i=V~1QW|mA~r;1OLmDAhW2Fh6fzA'
    '&Tp#PeQ)013zOiN23+kxPTzz0qD#*NDw{{KNNI2oe(>c*aileg`;g&r5t8S?+Fi-d^6TEH7W8Ly_>gXJ4#h2iWHx6!Edx6~!'
    'QdduTWf)$W;QSdZU5eSkJLZ%)=Mb2a$frYmz?8s9Y`?Ux+4-`J=dSyFBU&!W5cE?4Zcl(@G-a3g-ea?>qlfD5A%f9Q|g9V<)'
    '`;&5f1d!eUHxMSXEM%dT7N&4Bq5BfrG9w^Nh%a#GgG7wzY#q=`iZ_(&d9J=&p{JgZ168L-hvyMLIoLP{;x==r%3rbBe4Un0<'
    't8J!eUC%>9R0rX^6aTd#=wj>l`sJsiow45^@c;tB_I4N4^^MD~O-Mbedr~{MyqxzTVB~-&h6q^?n*)$7CI`RVh^*WU76X_Vj'
    'KZIR*M(x_ougLm#Bi)(4r}A88ToGZ-g6rCq?9Bcowi`>8sUin2~7Gw!7F8YmDG6iU~nbnnIvXDeG8siGu^P$!;E|lSZ!G!lF'
    'j@!pCpXsx@FV2Tmn}hi@K-=cUgy@%%}|wNWt>O;C0Nz7vU=Q#pwx3n_BiR0(*7piW&mhs}r9aVW`fAvR9M~=|Q7;YaD)A>Sy'
    'p^WnBKO&=>I5wuq1r*N3NE@MaD3do7%TpI>LADMgq%1(>#{?)jg2buT3*Qjvr_RG)ZuS#BEcbrH<scB!E9QT;l)5*)N%!mBl'
    'BIe@skgjTO^_|b2{@70XOOW=S8<=Sf~o6~Z?iP+%mh7&9am!{p)X*J#9e$=-2h>zN|8haEI_yWpAAo5|Jr^;5u6VAq{nKYDg'
    '6}(8i-(A+HDzak_dz?%a#(;(xH^P5#;h+7L_{9ljUJ+O3&mWSOsX}Zi^f^<b*eU$X>&T8YZK1K<Z|Vn`&(I=VP)j7<L;0cS;'
    '5PD7Pv&n_xfQD-=a35^=!LijVhCMux)Nx02|v>fIZ*^a68=;pa~fRa$&t+zr&lVI>X?`h>;1lq7P~f988wsG<u)G07LHq+wI'
    'ld^=U`vmGdS`)HTy15OhoNM>DP!Nt$hY%h0=lw6gV<)9-%aB1PB->C_iRvKkPX4!j)8CWi*EEl-SuS@LZ1{`xst*)ENY*qJg'
    '4^OCDKRmGfhZt1$^K295)I<YdVyQnYFHMfJ$&{bXt^4g^C6PzuhSq{x{SpPkU4$M(85DPeKO+|IZM$EB~dcX4DD1TqJs-!*@'
    'kC?M#kWHs7Q`0lc&#W<^;;_Q-W;C1AvO4ho7#|v#0(PDu#nsBYl_7JYJ!O$i4o`Jc=5|39Z;bk*pK4-7!W!vqmO21QdqD^#e'
    ')hY3}=(XO9{r~3nyr37)lv0eV(Ce|kCdX8pNG=12woUCW%=TwIBCmWJr7wMgm&=OS<f=>Dg9OWEYLD~FM?~7iJveII8H)8OL'
    '4yE50h{N2bxPREtMt(>e>%Rr<$J_g_UjB}ZN_VoOC$(pK){HBtHtXqjSOG(1h?$@wf-?d4C;I_q7)xfBLAz`O-@N%ooe?h8!'
    '?|B0)TFk_6KNqexQFu2<+(bL@wWIgTh#WT;!P#@)75QE~*##%+_Cv^mU+@Xz^2Y_SXPhZ}mTm89KrL)yH}bW}a{#VqwraL`e'
    '@RR(K#ruylfS$TYk95$2O<oM{;z>~#p=%w(IBJ}q<l!&Fg%rB`)@e3=7uN)&TU#Q`Zx*8uscpUbNwSuAj}mRXWuMOUAtpW(@'
    'wXni1M;%_NYzXAGVbgvNY*HpYY!&=YVdHi_n(Yj8_;b_;hxoB%QABThoR>mDhsM&V0fw&m-oOE_%_giG)nqUQZdGFy8*7`iD'
    'noN--X^bn6Qd*b4k02t*gw!`Ly|Ss1^J!CmNcWJ>)|U-<1s)%GOPuW<R7R5AhJ*>nNnSWPd1D&FRQsmm`+8DpO_dC{gFB3a2'
    'X?BmzCttb7Zl+d@oJ(^sMUyr1XW48>EOwyn$Ni{@$Q$dxaxSIg@s5alAhv_{Fo5@Ux{G&?C4b{Q)C5~*Jv?+)saRlXgO0V2h'
    '!H<+{xB-ZN?l}L$tY14ZeYJpp@M|h2h9@8H_)Qt(?42bH=dSNRW5`_BXbPx4a2S$Q(y_WEAbLc!6xC)M0L{Dvr>P0!7A3yzg'
    'W8AR+wqCd*aIn5X3p-{$Tdbw~%kJ$n04rXEZl2wF_{d}sT{sYaiz7~%X6PY+4c^4L-~FStNcF%6GH2ND`D<e}KZF!!1PqT5V'
    '}SQeNP!FE5$2KDs1+!<F_2~ih$d|wY<gziyoUw6vHRy?GBZ@b~0L^;X8{39}kJ&@wQXb>b<4mFg4KlH-x4u1M)s}}RD^#RkX'
    'I;b&@ngie}@I;XDEPPc`%LdcNZ3>>bZqSO8y7>%NH_4e1vN#H{24RVt5@270+N3Vx->6X~r&;ug3IXQ=N7n4%GvVyK>2R55T'
    '1H+yNnt`4JHj^o?#)>9|8=_xIyJO&)**1;o^<C!f@M=RQ_gX9MYT>uoiGb+x-SHhYozw10Fdg5Ok*OVWR7z^ml=;JoK;diI`'
    'wQ&*iV4uDS|vfX_DY!=3aS|omc>j4h|ajHrh8nXa`8;_k7A6zaox;^$qMKuAAV*`JfN}Fab}fr}=0@U20<`TPlQk<5nfLUk%'
    'rGoH^AC=vK<y6n0mZyLaZ|N8fu^9p`6PtfL5Ma<hXMq#zHj87>k01}fhuOze03z>W8oA(iVD75#6(5`BKDjBg0OUgPgXm~Y*'
    'C|E_fW+jSX*(vT2rxhDD&sUb|g)>=@7Gf$Ol@dYSR#URx(_=72<J`6l0MZNvTN1>d%R|ktodtyXcr5Oi@l^|DswK&nuX%8sg'
    'B-~pL(?}}CxdFBD=pCT39T^)BX@aT8=Bicvb72uV?4PRURWz$I+1m{bwprtz*gt|%Dn4U|c-ZCzhe-VInVcL7fZOTPZpuwh9'
    'hZ4L?UiBGlE=*9`x?ypN4%Ym5^~%vL#Y*^^kt;uxPE=m@@JYvuphZ~xP;=0iTTWnjr%eDn0EQd7X9@Hw`$lwy{glqd6B8<K}'
    ')XhuBESVT;Po@9LZubg8v*|X-_KPzB0HOWK58F1_LPVYj>6Rdzp#_1S9%)_>1o<rbC?SFib*K%1@B`S5VdIP7|FvG<Z>^9Q@'
    'x?n!On@-I}Ime(0s0omAA<NJ<oTT3q;aO;~i%o$t3`x*Sh#hT(FL)G{~0(S8QWGwsmHC56DwZVcSV6{MCia)G=$PUuo9;#sM'
    'a!jdY3`^F5!G2i^h!^orGa>2t+g+^C8YHisL=<o+T0~UL^n1@ckT;{zOnQi|Q?u&IWYHABP+EW<u4YX@AT3W-{?--!ZcXdD{'
    '#dU^|YKP(NGx8)B^x4S~IZG;)l#{?-t8}SG)-4sHNoZ$rc$@=plsKrRO@NkryP@q-8~du<nywG0p-^iD8!5bPle)@dnci0Rr'
    'X0>b4Z%`b^$#?J56s?xSG7x3Tl>LDA}0L>_-V!%%O(!3wiE?<@bz_o6<s3$6VB_@B?tqAz^1}gV5$!Jb8PMa=lMDXLDN*p%0'
    '-Rk$pIxYA8)+k_1SwEH}vANa;m}k*0v<vK79p8t+ES-0~jSQJpHh(kRxXEx9%B4MM$lcGE1-l9crq#jot3pPA`mRV*KQ$gWj'
    'K=;gU3p;8hhJY{IV5hymX4U%x=MTKl%RakWZOJ@K`S_-Izi2OPCY&00)&YtW^<o0tdvc`8MHfnmM<;dz1Ja^pg#1EStSObwA'
    'l$;n@rPr=jMPd4CYlm2&(MtyVfwvev~lnP*=3QeqB#uc;%H~xnCwF~OVC2s^b8aS{?a9m=>k7b+YL{+*i6B%uu-lw(f);$Z8'
    '%HUOy_7TNWUvymLxLEl6qK)0GLOVJPyVau5JicjMhHa->2byuh2x7*3q-il(*HdAJ(FNR_y^|N7I7edLsuduo_<JQWf5^*7M'
    'MVc6u)L0$fGRO*GH-6~Yw7gx&XdrR9DTs1VGEFkv2mk2-Snlo|5JcLn^1+X42fh-@TIHImC3`R>{~D6e@A^mbnA~6u{4m?v<'
    'r|{zMccqei}1}u0`o2&77g~0k2ah;btD{C3?G8nKjrTw6?90{6=TOrQlh@X#~l`72&zOzM!BU5{U3TG%B}dyKc)t%{d#mS!B'
    '3rt-G)U(oR9%0XiR^Sn_kfGxUMkW_R)BOEdpBxZ}HDY#SdWcZE(&4uQi={Je75@xm%&o_2S`*3q0ReN&RKh}>!nlg*@F_>v|'
    ';BG}0ntY|<wXDo~vM_m%TQFnIVMrL6lln^Ivj*L4Z$+aQAN|h}rbH?F9=r#clmRQ5>S5{8Yf?qTET5+8VakrHJ;yiAN#^Qiz'
    '`~Fp4nmF4YQ;2ijs`2%-jO^V@S(d}_8aR7M81H2;OY<GX+)hE^a$bwCH~|y|ST)tj`I4A+)ENol{2UcZ;8Odp<fh%Tly0mOF'
    'rrYI=uM&Vt+Ejr_g_LvlEe!|BPyY+aahBiR18gcPGD9i2wO1Fct59|zw`rq^ftwzySMPeDNF)?nDXm;tv(WsQkk@$vQ0KHF^'
    'tJW?O8DYy5f4)vvGdEBDw752V>a+NR{y~{`1oKr*Sb1kOnZ>^^dT2O<CQ>)8hyrQBw*!>t}p3;n$>nS{PBhGZ9KCInx6>$~%'
    'vQ-h5BGaSUoBkI}$szGl~E{Vg76fEP1tuZ%%4<#qCALb%L|v~2jO^)^Su%)c}l5;Ln~r`vLcyN3x64}_0fz;~_)ykmDBFru6'
    'tZ9p4Uh1gkh42Qj60d+l=<8GFoBUzx=F|l@5Hx;_Xa-sB1RSzB+3VpK?>qKAD#59sJ@0t_Q`x3M8tV#?Nn?}`G&Tpwh<I?w>'
    'S5^Swy#jE4G;b_C(ynqnWqyxq6xp47)R^6gk?QeeXt7l|T3}Q}bE2Y&E06uyZxNojIRmgSSR8|FrLA`3*vDoIq2%oL%>SScV'
    '|s9wvBEnBU{BzKUu?cXyNt_xdkU*D&9s0tx3+Q?Uds<!Wcsnj%=-U?*ntwMEt*suFehNbIw&VCJ0QKA{s+igff!M1{V!b{*p'
    'BtIeWL#j1wN}h@x8_%;N!w`@tH_Nfx9r>RFSh_U2arVo&gdDljZrB%dS{-ZSp69vOli{k5#`!dsr3Fhq1^^{nF+VCy)_~4?~'
    '}r8njz+BKt{W49*Jzd^Z&=(+DAas|w}1VcfYrXOkU@-Y;9)A!Zg@msCdxNqD>qMR5z^Z8w;xWnOO}3${24(k6&NZ9pPGK$+>'
    'pH3XC@a~%m$hEL8f@&l(ur(4cGB0ztZxp}&p*eZ**J-BucAwUVBVF31bY9m&8<b|ZnL6favqI35zC$8kFv4mz<deJ`Q6I+|a'
    'YZ#wkPc{-|xO*`=BIgIooiE=4>p#{%^UY_*8fS?o!1*CIz5*V|w4QU!8XagqHafJ?C!}>!E|yYRYz!%|=8b{FxUE*xPC%%Rq'
    '(SQB?IJOM!_d&2d2B<g<Z5r%*i^K?mK$s7*o&KNCTezi10IdGIL)WYiN6fwN3pr%AmwTXX{F&c!V!kVg7N^iFrykuvnK5>NH'
    '=ML$PyPKY%1*lawKM&nmqjK#s4^g$R~g5C7^AZ3?(!*8ON%>oLF3|emTue>mVLl$AaIlK|TuG?r_fOUOOtkx^xSJ%=6eov$i'
    'G|O$VdSY3Cx26PQ&@&r#PpG2}jgl>ngQ{L24FzH9q%ka{FjC43~aP29Y}t!yKoa=cBC>CRpDbU~D7gYskyCIzbCEH9HPAj?Y'
    '}ai5`#Xbq`?kuZODF=P7-dN)qHmNuPdOhnCmjX?gDGS^1j;7|``rpNl=A?LZRs^ppo8P&%#J9BYiC=x|aD4T*sUBufjIU!MW'
    '`zAd;<OhP0B<E$WFR?=J(SifYI@cK@ACq3zB4iR)+%?A(KSRMQi;;hjC0*dAu}nu8o)zI}MZ6`}q!M_u>fQ<FnQU$a#E=dT_'
    ')B)KU07oY*YEUaNZ=HQtzIZ@y{yXji>b?4`)BHrBx1K7+$s*3wk~`;gKg&OKnwv5iR>{GcIjMCopnM>GVH)l!H7>1>>>m%-G'
    'NoDHqP+KP~Q2}ApEXOzIh!3CYofVVk&8I8J?SMkN>dSc}FM)fbloPmfab3j1d`);R=b=HzOIF45w;VJV{@HKHO>p%Pf>hGdG'
    '2)Q5bFj)}3Ttm~WjDEiEnD0UwVEx@yv$vw0e$eFl|7k{w4b$y3Xcr7631>D0GWzuRP|@B%f-wj?-OQoaZ_xG_q|=M21HKdP#'
    'd_RbBOp@~v;7PZ*6%rfs%2<+P8k8ljTKd8xEDF6$lhJ`S~9Kk09mDP2R_cb59&k7y!Kg&y{ooWVLz6I@I7k~tHvBu0M!z!m^'
    'Tw4F-fP5igC+;Ku5k^A(mDnc$rfj$*Q?~S=w1UwwZ1{AOZyrrY6?1TU4=D%Ba|1ou)H|GX9GxA<JBdkbBNWe_-l>JHd{20>b'
    'uPH^C$~hN$B8)>RsK5i>AYjqVvq7VLrenwQX5j!$Z0YUTr5p%+zDyck|t2&I=%2cXXWT4tr~H+l+WF&Zn*8;{$_YfoLt`ZJK'
    'i1QKP0C8gSNS<=zmg+0sQgc4JK?>Q+TLG_;Jl5LCj^GMbV-bG54zrH5~`d4HttmzOu?HIH*?I+P((`t*Ut13i(-~E^3fKsaJ'
    'kQ?>eG*dMd=Y!*ZW~YSTG_;f&qgsMx&8IdHS^a@dXvr`L<yd?CU!)mQ=*2%uiG?Ni`=)Y2yn|M7@_G8$59E5ggzi@$q2i{#='
    '#kEs?jNYDC*m<K?K+aD-4<Kzz*mcC+D0jmaf2!%IExw3L>X8$EE@Z<~QtNeAa<bOo9Ql8TufI)y^9Bh2*jo3*hhP8bS%+ybH'
    'uF$i7;_l&L7Xon~3X@=0|HB~}6xfN53#@G(*QsX(1f?>?s#-C>jhW)j&)ZFBGNNJqx-fZsCFSgSv-ZFK=I(|Zdx{nx@~$eAD'
    'KP18!N?(x`im%#r40!Gj-{p*URLT~KlBjS#cNJ9{+&U~u4uDcGHKOX*eHEyUQW6fPo%g_s}9ymD_A`C7<Zr&z4Hx}idfoCy*'
    'X;06RAyyQwlg1oOkzC`Cg7$tN1oKQ~6)X=Nu|Zo3OcMggZpOv|zay^WMFI$JW;Wrjdei{}X)NUzQ8pH(#P0IKhu^urPJD_(d'
    'wgT)f4y9WI<ADhcE&^g6T}OC~Dy|Fc!}BKa*<S^3%8KSkJ!m5}a(bMQoICtJ|u>ov`~t`CO_)_jzK`A5DJd-8MRBJVC<`ZEw'
    't=tu+;;g`eY4eO3cMdxF9fBX-X#?hUU6f|;VEvJzZ3M=Sisz)9pyUMw91yc#vY`^6$(UaM|7Q|}bu5ok2nxOc-Jf4ewc=Ydh'
    'B9Uju<k-2A>ZU6tSqg`5SVr0lXV+QF<)gFd=oayat#)^zJpFlC!uOd**sPOTd!h8r(=Oi_cZm}@54^%u{O)aZis%Q?4<~dIn'
    '!v+_JrT%ecq$$(Pu@rtsT~Wh&!yDetvDJ|iaRc6XiO<Lb5jGDE9Sa693hhm<|3>Tk(VP~qIKQSLzHrYW?H*#1I2h2PVLSgtY'
    '(|noEnPni(1PoSz^_*{*G#Ac$ZpSS<B%(;vFx%EJ^fdI{1c69*2C_<xPwyP<iK1y!u)2$z<och*a-w$-05|s$Kv36Sb!2!Fc'
    'KMcToZy-zcGj?CZ1p4#B60P;Z<ObbxP)R8{idU~YP%>RNbzPzoya;>-H)Jm@jVOW7&(pE2dD(#NFYBz4Be?Ya6j7Iv)9GD00'
    '_F`l9980O*9Z@D?Ws*K33Ky)MV&Q}uSU+nv1e2+j5^;`gm??Dj1_z?_I<J6+k&mGs4Husw?gD-sg-H=oG7`d^Z?k&NRU-iTA'
    '={`;x#X?K1=Ko=7g8__t>Rba3JrjJ7Vn*hGm<1&%Szs`fg1k4r-S4J)2@(N97JD?evnrD~aTIr>{m?fr+g)v5I2Ix4-pc&Pd'
    '$>KZ(UiQDI(Ep}uT@sdTDiw&Cr9{!5R0q;ulXdHr^xgxWe2*aKO^9SiFj4e52ZaYC}1o_onff&OM@8G8HhtwXNDK+t-%xMjz'
    '6s6vGSkVN?z^T^Vw><H$VY>vLk4Sd_K;`GNB<H6$Vn!XYS{yYDB=M@kkp2NF|8dsn1LRyi!xbS%_?#J<~rwTsgHHj`Hz>{Sf'
    '?n!3Jp~BVDT>Z|Yr$@0^#hL8QHl#yb`vI>o%5!rZ|vh)Z_T1hLi%D0^mxJ-CDdp#>A3awnXlBPgi*R3}W1(Q|(~H#~=*RfWM'
    'xCqWGIr`xqF>Yh|*j-c7}Y@#~@+M7sct3bk5BVD;ZGC#v``$wy7%zbsVhXkjPDz@23uw#l|D^y>|G)At9C|D7l)Yly%SEMLV'
    'cB53l!(v_`4K+=vJ61TwVyuc+*-_;CPT+d$$lGDTsykEdMh$;W+}+CZ3B*I-*j4duOK>21Ed%WJ5{hk0fp)t6_fKsDn@gu&J'
    'taRt|B{ORSg!g>g%wxr)JM_1IT_qHdJ-5n%I!3`UQnF61;;x32lz5a=0Yzw!ae2peUp#ym6X5%nh6+JoM5k@qMxHXK+0=B3D'
    '316&F1gmV-l|dw$iS&X_j0X`tc*^hTp8V<=PzKkZyVd)34dw^dYM8)r2)!f7p7(Bt0AfTMh7kljs^I?@f~|=<1)P_w*voQ`}'
    '0cDojjLJX(ccl}Wg;wm6snp3lOV%GurVjM03@g*(FP2DePj;c`hM{-xV*L{((7X7P^5=!}9?txQ2<YSP)uGmfihv9n0_vr#a'
    '`eyd8h--Y8T3`pd{^(RuN27kj+4wAl~Ckvd8ne`S1Nmro_7}Cix?4$fmYEFnoM4ma#+jd3<G1{t(p^LX48wvs%vGSMj<qJEf'
    '?n#R;jPL~N1W!J!_!4g?yK!&Puy}^HGlL?ft?}!fmU2H<k1E_$Ndmb@*>8)s)D1vk0`3x$%S-I#f3f_|{*!O{>?#XQ8>h;;F'
    'Q^ucp6NHcP1@+USMaz-n1KZH7^IAHB3c%j#JK{mbr`Gcv$~p$IuXw_53fems6i+_1zHNhne}s*O8)8x9Gare6rwcKXk-$xqg'
    'w?{{it9YS7ewnz<pS3)R&=Hsk_Prf${;?`7bhxwRAj>D&RmXh5&>dz0VSN_@Jy;>q=Ja?q6pqTzgPQDL7I|ES6r49Ia*jH6z'
    '4}DA>D)5cG1?|5QGk&!o8C;@M>u7NqddRYg0lTjE|yYyH6oDFfnSX<Du1KEjMW!<I{(JnWB8Db|0bj!`fNV$c{c2?U_d<KQB'
    'RD75hZ1ebn#qV#k20<9hL!pa%eOjZn&U$x_{EmICbyk_B73w;3(+BSTHt5Q^7S(c`E)uA^<Go`@j2TE8<;~@!kD+%%HLr#Up'
    'yiuav!@txUUy;ohZ&|JO$1b8>j`+mjtnD@QT;3-NDfGKM6jP#g5n)I(oauF>P8vvKon6Xd`5=U4n)qB^F&SN!KV^+M%d~@d3'
    '#iSYvZvq$syUPW0jfHM#$_4a@QjB$;r_+%JC~<}TaGr)0V1@j!ZkSAynpJ4Ej-ONLH&icFXS7cyD278=`C<3j)WK;mOS3a4G'
    ')1tR2^z4LvoL4Um8=^tRSJ;;jl&IVkBa$Dzja&<3k?5Nc@j7OfK=nL#8C`Ed-*%-|A{ZUm|%JBKP`VBg^e#IhZLflY!@g#UQ'
    'p{3)v*l{V*McwG1A1l8&N}%726P(#dx9F^v{tNn4~lHvG2pbB=wf^|Y|FljIlao?=1P!C`2`PLcv~sZ>G>QT8#mLO-mbyba*'
    'hnT64GZEhm}HBU>?+bv*rG8*X{Ty0;jA$`tkJ8<k^f3?Z4(0v)vPg)3*W1^P1Kl0yVxcNK|ziJcaT~9?hLfbB_=txZQ5?cm@'
    'TWVmB=ja+)gCNlYbP#wd=3f6JjVcTvYaVjgwJD}a8gLMeWL*U)hUaWNCmF;P?mRBsbts3ZX7}@r$E}R7X5kT`H4M!_s^?EJ$'
    ';Rs5@Ux$;hmo?STX|BZ*|iw=^JS0+-zU+NSatbU+0d!W>P%^3WYN}0mpXSv!m@Fbvs?^STF{z+R>5Ze^zI-a2{l*4DR)w4U<'
    'Pih%yc0&z}~0^xON7WL&IueSHlr7BJ-(9&{{Q-G+gGr&f+V(T%zBev#w4=HV2+!NT^fDMJvpt(cvp;_;SSu<*DPLUb7@m9da'
    'we<vfM40zwLdif_~D-v8$qKBx`p1aQlpeRerP9n9zML-^i}NNO<`i^z{RtM+&j!VTe69gT@pa-030*4nllb?FL8psd0(SP5s'
    'NxK0V@Fhm-K(t|laT1pvGLS7-Gi1)A}0e<JZI&q&;n|SqB(So#>p_sZuc47q_*$!S_e9i&ggnI^)!!kx%$UGnMhF+7Q6)VJ%'
    'Xc933fHDry4o0lG9>}ia)-V}*3K%$nJ<ek!<BPt<rC(Bk_4vLL<AVUH6`Fa&!`8KffLiB(bi2lN|GQ5Xf=_<^;Zm6zPEf|uk'
    ')i)jgkupaC8uP*h6V0W){OshDh;<>5EJaO+%os*z%c(N=EOj=VSR^EzK_4-QIEI$n$V-U<PSl2&(D@Bo#Og5zoY}vkp>}~Rs'
    'G%+^vxroiF0R2=Z~I5+maSjCe^)O$7+I-K7q4&m|m8_NkhiP$VBQJ1qT7iMl5Z*L-9}dDB9V|9OXaB5_VN}!n1aQU*t{&tn('
    'L)qvhh3SeE`c^rLS+fhDSAbRqtDwpWKL@R`V2!@<x>>0_2U3?OiU1RX&5-m0!!R!Ee@ufD6n?pIYd)Fpb>@%`102i$d;=eNE'
    'dpe#_Q)<H}y5SvI@EU^&3Wgs@uu@;ZsPe)9D#{?1cKu0?JhsFE<<N9#E{wWvGZqDV8(|SnIg`t=;ENnrB;Y=Y;H^ocytZuyY'
    '_w0*!#F}n}K*8m{2FT1^h33pXISvTU#VWMzM}sgVt8930PNvG{yHmo6?|rdW(2AW6i_FSdAbd?aJ<nlXf^8(iG<2+RpAM6nv'
    'F#BJn#R`}qvDjipDkonr<XtT;(EYN127f$bm6<74A>rwn|e`0<y`C%^Z@{H6-AHMHjMYTYk58!ieS)=q}WG;?QlMYR~hVA&p'
    'q3slL77mv;6eN$CA{oV;0DX>2ytVs}se_MzZh0aB<|3Nmhm8b185yiU%0~+9*s|=M9M`PTh>x0T4PL7I{=cSmjDgI51Z?fP-'
    'FMI)I=FCg>%O+snl3>$~OwQQB-<G_qPbdTw#=>)SZ4u>polGaqB|w3I#sPNp+kQYkH(D(yb5<h+Fh^UO>=p1UUQ<{YWt<gwA'
    'D`{+WJ7;7UJi|*#NeF}l^T_lZ}?#T=l2Qq;SkmkMqwdbnbt>R7a&AcB(r&ZSig1X4yS2CXfzC*kfuL|T`@L52H{DX{%nSH9p'
    'B(#PEO=Y(GipckQYZBn)7Z;Xp!&aTov~G%WcX755kOLrlv;5dg`GU^i*Wvr42}yrBgiE7n0e)mVinwk73ZV^mU<Ini7(-s1Y'
    'urXq?4%>P-6BH-RzYj8M@Pe_f>^kGx$yfin{r~;Q4A{3kT8XN<K%I@;wr35d;tx*W?HN!(m9>aeU^bNgV);?x0l-7i!JNIsw'
    'XF^6V2pp!;q#1I*j_Z*R&aMll~g}p-ix?TK^OtjPWmXe&2#@J7i2*=Npd{7Ffp#=IlFkZV|2$BgJhMmC`armB@k*Rkg`oK!%'
    'IXUd6dES1)zj0KyFCq+6dN5{5Rq-uydZ<)y$^-}OZNe8`4?9$RRz5PI}KDN9^lyzdOzEX9=F=E3w<`J`paMly?OPL5iWcn2U'
    'WWb4;(C*NP>Ub0bj<3|pHkypjTSeL-MtH#5-@UxojEZ@?%gBw!dS`s!@YM{TPPv}urS%?~5I8kz+ETy9et+PeNE(a<K2J`Zi'
    'zfXh@Vrs{EhyQEy+I6!CAeaIGToB^O^(o+$E0kQ1TBtrB7PA2`4_47%ydC)T?Hn#tSm3VLmB!+mgj}0sJL4MY*xc?q&puC_D'
    '_O+e1SpQW7i;A*zs_SNwc$gdx66q_GC>y0FYrQ+${H|~dAGg2Jx1g#b9{UDRANgR+!N85CxW(DS*rxk@z>P8Eg3l+U%J*k6l'
    '34(B+(d9k%9(NwC%J(pvX<5>U^Bv&)-R0jA$Xvsi5^I%S3m^*;zVNxf|d3qbh9HttheDn_pL*eY%7qvoz#qGdCX7g(rf=bm^'
    '7+Uf1n~i5`S}oLXx4Ja=6vD#b`k8@*}NSx!$EU^TDP-T7~!Sb8D^cFhQTPLX2nd@U^VK!k2n@yEku5fnCHJ*|q4zQW5zyMp?'
    'tlfA{%kRw51_ZHKbVB1*PGJr~fSAtl4!3P{Bu<pWn`@}y28ImtKkoF?MVo3hzax)UuzBa?$^&J|%H6r`)y)S?2H=j0JGUY>J'
    'EtnyF!oJX*JPmV@j|b^lR9)BC8HRf7?jW1~ddmJ96QJ{QC*QpgCZhob=vIf{RmrpZ+z^Il)<sLa?i(-nDPl|tnjMZ5jiy*gM'
    '~`*Vs7o<S=VRG=In_!b+Eeb6Km>+TH?04>VsSv34%-YT-9Iu|aoy<63H(rK)G9#@D1E6sCV#DBVZ~g}&Vi01MRsW3nK<Zape'
    'Hm2Iu#{*uA;VfSgVon-iFaumcV$~>ml=cH@6E#7T92ei4BATv#cLxkV}>y`-~Kr66m6qy|}l~`hWpd47(y!2Cw8~WvwpMMuX'
    'nmo*06~qfPno-WgiotFgl1$OyKRkhRIU=_iB|K>kf&2%^p=qQ0zEokQ+C#&|O>Y~{i7Fu)Zu1e4Ie_Xz!_o=RJoaOW%sG>f{'
    '={8)g9a$1lUMAi{+?u_^b3vnA_MZL-1UmmPs@1Dl>>SLHPh(vF}3X&|OgER2B0XA#l!g7HWZZQarDbV0*Tpu`|>41NSCf83^'
    'J1zUoJ~^2z!J5NlrXW!N^&>cueF|alV5qtr`Q`0*5dGYH_eO4#XMVt7w334sgn+L2ID4C6cJ|+nlcHPSX#LXiA>rfx9X<-~o'
    'a5Z68wE7qf_O;r%m@N$qc3H4m5!0ym9cHQHlb60i(v0F_<8IpC|^)g&?tRD&YEro+Iw6cGr4)dn-H2+)a6(xDNGSSUIgjBrS'
    'b5_GwihCURk_fg2+i&>nVn6IQ~na(=Xg^<jgNmhMIS4b4OLtUHVrIrupT7?P(VZfR*0BhLEq|(}@u<&pIfEJ7bq~;o!27wC5'
    '!0=~cEzqwX?3P?mLGt!=ZCui*l1LKc@(DzvZrZuwTN2F^q*G@re_;ME*4SFkNK@EIO?E2~j6f&Ma8WxmMFUMPkp-#-1-1{R{'
    'F>QZU}8P&tu@A}36p3UGF7jlrtvYGK=sA$I9Ta@$I5wPlR{v)x9st@meBED8kj6|NhUAv}|^t5XY`dI-xT2mOqBAGCl`{gn*'
    '*rX-(Zzea?U^d5hnuT$t{NV0S3=&orbb%-K9SI>5%07k(QI%=;{0=FGl)Beed@ritM`Hc3>|<(WS6;eQ$d4BpaE%j=bauEy2'
    'Y{T7mL#je_lpAGCMHX}uRk^6ujj`u=j_@`5rY6ky{`9^9fJMV1rW7ei6TFGNOUNn+iVbKqb7Ov@urpGpP}R7^Jv*)!wj#Qr6'
    '1-=>D?Dz#s6_kdrpi5G<`*BzghXkcHf0HnPFyuX)@>rl2(=`a=%x;h%dGD^8K3ee$V2&gZ(wji8rCn%^50QNE}#@zf?s~SBO'
    'in2A2_8J|CcDL?Q85>b+9~dYDIT#yQC0E1qRKK1??#yb~8}S>20nD1+eanW)c#6o0;+jdg2_zTl!iO(%#)aK)Jv!z1_6xx>Q'
    'tcp*Xh?X4@rT@647?a3nv%knJKx67RDqn=5~nE-4g#~0*6<sKq1WE5PlM-L``V@U`a4h;jWz=HQbL1$qHE>W@<CC*Um^@tM{'
    'lM5Mrlqh?77U}W18}&iAxYLZsVT<7FhEz1p_MJ={!Uc8)k8PQ3pk!C4y<YR@J42Beq5;0IS>l$$YO^O!vA8@JRyofFuc(7L_'
    '__d-DmacvSOr9v=Q`BB15K~ba?@OGeH*_H=8UDUGowtlCF*1U@5-*3^CgI<=}D?YDSi}{=@fW?EbN{&l^iwsh>g0$>YYQpvt'
    'BD;Q7P~MiDPkeSuV&Mz&%=N-N;4}pSf3-Fca5R=cc1xS=~m^y7arjHLHK*8KPdo8O8&MmIZ>;x8rJp$uN>-y%)31!hVI5xDa'
    'eza?(BhAo%-CfaiWyQa&o!J*CsP>Le@4s66?Zd-+SA9h{tWBK(3fqpno|@3s&Lx*_l8)h?J)t@K}mpF1y#ial2b(YprD(O%A'
    'Fi`Wt$W_&Bn(@%XS$=(s$u0l-jHA02Lmk{M-Q-c3!Xr01(2=CTjQ=AF{vtCE*oy4})BSVDYGAS~UCPAOnt;l|Dc$IB})Y0di'
    'qqg=LDDsu%E_TWK>zebfy1=2py8W`JF=U{Mqx)%BSDZT^K`6LzBEX;o-zcuQ=e`t&e7C{xxjOJ&np<opWW_tfPaFxvUEISL8'
    'i^N4^WI!l2Q6V;{ihXrP+Nenf1FKL=<==V3>{_7+XOuA%x%cPQpL{i+jvRh1Y>%F-)2EiZqJ;K<=>F|B5Q_nD@xfG>Xrc?ti'
    '}axa!2ePMrSu?L7hsIYdS7<jLTUn@$A<v<@8sVW&+q~y^gJYX8@kUwFycs7HQvI4SLm!;oEzK(CX7LR(O<HZawb2f|&+q33O'
    '6qU_9~o8PI<=DkbAe9cwZl!#I-pEtQYz$N_U0s<Uj9Ib&aAaSVQ{LHUxi&rBDvZ#odYXB%;9uj+CK4Y1xJtJl=tOg2nNub^='
    'M<*8p@ibQEM`Azg})1#(iILFEC^&N-U{Lb3hyafVUbue>l^>0szQw*LNV)~{dP>#uJNiF+LK_Wawv-_jX%iv(+W7lC^b{YG+'
    '4lY3ogZ>-BmNHNDDYRmpw?Q9b4jtqpzeY27EF0{BH!?|$YLl}F<WutUFa{d})+uqsMUyZv+RB$=uce#U9QW3bWq#-N2tIUEa'
    '#i-Gi<3W?eK9e_wUxY(W~$3^$djv1h&BO~2=bje*wm<O<m>X3kWbM+p(x2JkjN!KWwh4h>@wT=O!dE3{VKwNKfM0JIp$zcI$'
    '9tWm-P@$e^94+PTcz79B}d6+Y7<~5G2OSfczN@P6}+ll<O2!WzWP*@o&>n6z9PzPE0A!{sogqTx;|oBFXy<XsBv*V_)^9f;U'
    'G@hV^hvlZF-9Sc}j!H@DkjfhiilGLjg<%vWc@`DUb`_%`|Ec@uc|N(+z#{WD4NP_zof)%GLcLcbD$613+O?|gX5(lEkf*c`V'
    'mMkota(^E~@xT4WX3PTXyCAMl!t}r}n;hvS0VJp9T6=3I@a1BkoZ5;-Q>P+My$bQ%PlqK$|NT8P^_MWbrB|oF+C#E@J=uD*j'
    'R_gh&x#tNse+yxZA=(>|DbwDZ!(0lo+4JCHL4U^9&o?gcM#KS<K#{j5!Es0zWx2$?i~WiuI06_}SPd4yYQ-Ouopf$%c*{jY('
    'n93OQ&-rxb#;w(DSB5-V)SO}iCDx<QD+uS29v-&tGx?1J=Rw=UAB=-Djy(3w5I8W;yTRKDEX~;tqbUvkT}x^z!mueL2Ta0YD'
    'sW^g;=cxL25}@*eb<rw~M5mLF6lk0;LuC&xO-g-3@UtkAwmM&Li>o9`c+Z5jh|JyG5s#2(=?Gu5gSVb9XIqb-|?ZEFWn2u{B'
    'JXJx$rX=bk;aK6H)3&sGI3IZ5teJ?vROjR>vt<vj)$W>HQ#u^E~TcHnQLoCXNwJs|px>Tp_+@B%?7K{{}W9Y*iI(e?j(eb=z'
    '^6Jjla0=j|eaf+N{QapD{%yxxrksLUAq7MIe4Gp<Utt_3k^U3YN3Zy+E5>o|eW{tT6Qbo_EgW{D#6lVGR4Gvw8{%!}IJAcr8'
    'f@LYad{X((c^(;@{pu4?(N(ki+eqpL3w!?@2NRtrVk>LJRRTTFneysm2+IyXi?$+R^*IM$;!{@&sC~&lB4-D38N?htWB9v**'
    'm4_n7@Q^qCUm~l&HMlLR@V*8+ge{T*@nCn;b=F#2vynUXYRp5v<*Qem6BfX1M#lJySmr36?bg!ff?FaK~BVz&z%5G)N^c6+2'
    '8heGqdf+UTo<r*KRP;ie6n)*;z3*5Nf7gP3<!&k&u*ZbJ!*o@77-_AIZ_BXv36qTEhey+YE^)F0ayGOgctN=m3be+Hk0D$9v'
    'SM$f$g?e5dZebiuQ710b_59yVR)%VTZ^;b*lf-$-eIws3z=ge>6Jr+$r2og<ZQvr3esyjK7^&3BWO?RvAQF&3RWemf|)!`Vc'
    'D`hPcKs3gFP_KX;3+_UbVZ9v+!ihEKL87djze~C@?)!u*7-otZcLDLPn+cQ&B?!^uqi7ZVgN#T?ZZ1(N&!XoLfienli#s9jC'
    '2Q~?5kEN3uQE~pe87n=eXDU(KlXx}TrEAgF#=8LN-C}AnPDz17-tmclIZk=13fAxmy_R^eV%{^b(C;+4Dk72zo}WOPWO9aq!'
    '=}3P^4@rL#cF|}J>y|Tz0~w09`}EI-9u>A%}zXT1)Dv-JMOfsH0>w+?@S~zHC>gW^E3Xr-Pkf3b7?!%_K}UtdItF)JgOyokQ'
    '&?Jd-xC>#+nlZ=0rWzyMFj%xh$^<l6IY5Yo=-FNTOOE@#<S*bJy5F_x!l50Nr)9Y&^U!x5X9$QgHiIY+7w|qZl0(1otTdA)D'
    'G(=ACPV5b#JYJ)jE*m!V@Hr>8r}W6Bl#Sz?v?4H8Ascxks862TuSG2m~mH4iOB)y65v0^^B#Mja4!4cv43BPD5Bk*vv|0?0Y'
    '|y+{&i{4mZ_W1&tlDl?gEsI8(rFGFHom<ZOqplT@FD0q~iHQne<Nfj?4Lj}&mD-0U>LDd$W(L~_Ann#p>c9VfrzL~y7RbzUD'
    'U<8r+d<eZbA19ovZk!IOW!nQ%W|<GsJDhW36B3bPV71GMTT}o@HxgB>Y{ctDFlMBflkagZ-?H%3R1yeK%@2=AuC9x4Gm&>3w'
    'nvE=x5d{M`<OBrBt55){r~)Mdv0@x@0-P!Y!PIu^)P~Z&ATw^k-b5mRsur<@l6gI6D~+!cj<HOpwFTYMTDNS3$GiOJ_M1ty('
    '?V%D}RJv?4i@5L4JR|N3%6|N<)R3Te<cSRZ<1xj-C-ecBzOQ3z{<xw2#N<+Z=EYBZ+pLJJ(r>rZU*P&~TZ5f6Ok89!aLmSYr'
    '4E#i*rv4u`3P@KoVgwDrMhB|-adg&jWbZCyuA>zQ(tN|vXn)9`7KnXPIicYd|>50ZqFqw4e^EJ%Fpr5llIDeZ#?ISIQo4TM4'
    '6f@52H&A3x>CJJX_wySssJ96B@;<=dn3LKELGB}Xsrr0Tyx+XWYQ+Xjgd-0j;>A8&@{RtUXfp{zv1SZ^<If%mSu*@=Zy;|*e'
    '|A2fjGs0csh#!eC{wtvcBCSE&tso0+)?5L8s{)DDR_?jy;#9AbkBGaZ5yf8NjUQuej=oN&SiLkGsQn)Ob6*A$+Rbu1PuEc?n'
    'xJLb%uHzX@igMhAlU%-h+WLi>#+R*Hw@r1mh=xZ6pB5KG6>jA&x8}-8W9Ks47(TJv&*h>fR1*loDQ`?aqo4*_wVd$##q-59B'
    'vnz7TSR@=?5F+!nqKMB6t79b@9FZZO{>`N}M`srff^*YTX%e%9gV+jvEHrnux`{{CeeP6gXSAm-g#~5dqj8TANi2*KH@ZY=~'
    'l>82CDiN40>azuKh@l}zYPEUkG3-aTD*T?JuY)OEDV6m>_9U|_-FVLR=hA8}O+M{!=OrNs$=kS=jz{i)es^pOLv6d{UE{}ZX'
    'j1)5-XpD4^Q+E?d835J^>lzgH4`?lG%N{scIYXs@hQw*Dhxt26QVB-t~jVyk+@afrPqZB=}{irk0?JAGLUOujO+@*{OCxRjx'
    'OyGk$)Sbh1oN*=XKdsw$@UV3-sw!x5m<<fdfG)!yuV<WsrJj){d1`}vPx7Pe+KW%%`vmb-QiJ8g0U%4=H(V#Fj^{+%v;&(zN'
    '0Czy+_gi|8^3v9(5MJ~6#m#b8LzO4PNJsB&T)>AEgKVnp{<F=etIDmBT(-z&O~%fXSWV%pi^miInCTF(eARxtJ6t{L?k!S-P'
    '?y9%#pr@`(Pw6RKeGt`OuPq#0#{ogH9Q80;N);MM<;~1%JJ(3a19_A2Tk1sDCzg9Mz1jk{sC)%P(ypvyiP^MPIXw9C;a<`B2'
    'mzqc5EEO$i`xw1-Q!E)9i&7L!MLv_x>1&I97Y02@LJ+4Olnw$0OD4@@q8FX|X^!HFn+k!iUdA%;Oa4hJ&^&(M_t$)*rLm^<8'
    '+PNMEADX8cN7sE%!4ogjAcl=@=t&ZKJIe}jFC#Zexh6PaEclo@vz)-cY1ZsOOB@e9pqo?-re2*;h0Xqf>ZT9Rn$Zs)vsN=Fk'
    't<@DPKH;Xwm!``o*=!5;N_7ODQjqw=zzt5melM%t(+Rx{426;<R18la3u*ljejXqqL8&;$1ujiS@C}-{r^W~fjYIiJefiOCj'
    '6yWp9B0`QNgoaLnhcn3!M~;X*!Y$qCQzHld7wgJR%~@(^y2pL+Pf*j+uq(uT9QlE8A%Udaol_1Jx?7*9zjf)Ugaix9TL+DC%'
    'h*R9_TmOX%LJf5@L}lJWwcac*>@cB=(JM1e+d%#8HYpOV{&TQ0`Jb%|FRs)z|#VP-SFmzWgZuLzKPR>IfyNUaba!)qbs_iNV'
    '(i%gkc@EcXNg82mw2)Gy)U+=Z<=dscy4FvYXwZ&h;JSw-wR1j610leN_-pjx?;EWYx%0}X^{4nD&(Dg8JoL`O!vAm1?SI?7J'
    'VZBnaOD(A$XJCZ_vOcXCn3c^^_!ufeBecIqb69Ul~<{>s@0U&Z%&O2E1to5ceW^rhKdWqToWbpaPWfB;dsL#n%&yKA`1j4;n'
    'm_Y)^Ao#PJK80QC4RfRb#ihiy05`f21eowNFv}K4bo3s=Q&mHp&O}=!)Agb_N1l#P%24)(Jnk530nGu`&K^b0@+ySj_fu@#h'
    '!?ZoePL1&<-E!B<bfacW|8xGK6U3tKQA1^5G3{Ud^Df#6WX^XVfN!@Jrh2LO9pFWy;|QXv8v;rP1tn64QsPmAo8c`@!Z8mzc'
    'mcO#!|`sV8VmJmH!5R&>N+0!~ymv_QF2Assf_RT4%2v?Ub*OIaas7Rv%JZ&2o96<S^L_w4j3Psg2d*(0TEoE;nk<DT!bRY|S'
    'K+<F_#1FB3}@(t(@?&IUjqe9rvNmF9`gu8RE&gJ`Cg3lAw4wQsqEz}c2nqf#uf_N8Xbqw7$ntBD`+(xbV|*&RVGA-+#hM*t{'
    'y9zI7PK5)9H?JY<sxLq%{4TM4A_$QyaI&BJiQt}$LGBdM!j%Kr$%UIH;W8rn*9XkO4$8j_molVMzlLBF}LGj%fX$fm)W!`6^'
    'k5^V<ru_tN82;x4ISR&4;E!t-l?u>F(Cb1+F11rG|3j#gPMz_)+PjpsEx|;+sjK4&4dz=r-b&blbwRBcj}wB~xYpH`3d|BbZ'
    'wH5+kY7&uyU$|0=X*yAWMZ)v4(~N{z8}?~#@sFbZo+1V_!0p4=lc*%M^GZFozR_=Ems$ns!bzjTjxf8^HmI?{k|c14UvkR%d'
    'g-|)^P3h+o`~<{khBWa+0U15iJ#;8_*B0R1#Kq-bBG%AEF&Eic#PY!6z^|JU1cA+;R_}M1d&yCkOwWJ$UsXgE|=5#$kw(_aQ'
    'C-tziFpM;kFhH^28?Zws2dlh#myF@0c;kV-rF+pFJe7GtQcPuOVl{)Y_wW-EQ-YW4h~NceBpUR(gXsX_dh6>N(~$*i8tTf5R'
    'jZulPsl!8KyLJB7IUDnaBF~+jM2#Kf6=ieJrA2o=ChAF-+YRh>g0kuNdzjg3UACKB9LGKXORM|5@Ub)>EiXJ7xtqz({PN92!'
    '#*Qx2j}24-$P_2^DhFp(`Ep#Ma?r=I@mLv9X=)+11_nIa8$0?I_RachwMG}b<+I<3f3a>Z!^&Z7AFK5A=G*hY%W4lr6Osp4%'
    'tp~-v(8cuGv>F#U5Ud?PnW+?0_>bC>x~u%-kUH;71XpigJG2asc>wl6oY1->PEr|ntIv&e%i{Uzv3fRBH7RH`8!7b>|E+Hl{'
    'XvCqxdJIUdaTKQELP0wA)6$cvImU-~iZwj(RXLu?YkdrH**8IEbO+&a?Y?#yNq+j^Pqn>s{+W$?2Z2W2X@Kev7fztm`fD|B2'
    'i1aqG<lPdU>~&XQ(@`|^fz8{RtR$6bO!4@%Fo=IFaGI`=7hqkTW;&ZbFuvtK@^%0z!jPNxayJ$L&ZEg-!!UIz~P@)CXwW(sA'
    'O>V(UO+BX{>#)$@pc4)u9n8052b0ubElp7cySX-TjO^iRYUqHb&?!1uH2(_#=sNK&EN*P|)Y7pIe#uD+W;;Nu{e3<FX+CGuX'
    'xq)D%-?z`=U;)ADV*>k{C)RDeIi`t=V(AEMI|jr%Y$T}TDY?C>HrySoqW}t1j;P~>6Q<#lI>?ztWqB6Av=Oja<1ao>O%)seL'
    '=c4ocNH}+)*T=mR@FkfSf6dtVO~K(d=B^wkoR=;2dV`S+*lA8uqo#Ii<-q#VLs5iUQoa(sR8lu=-czd+{jv$q7dLo<zkgck3'
    'jo(TJuyh`)p;rTyFxc?DEXW5?JWx)2#~@?UzYOszAxWsh-G;F<c*POSis;$(Wom!jM14s*PQxeJ^of5jSDOjd|~r&}}GRbon'
    'JsW7sJ8Uivywqe!$aj<4k`ecNKdCTPYr4A15;5#c%WWBK}4sV6}UEMoufFRyJJ6x0Vk4)8B#BN@Dm@1N`rw=nxsqsCNkCksr'
    '4fV<6a+PdvK>ZTE&V#$f#GC9SAxcdufQuErnRL9QRhLoaIW#ql6M-Rv^&Jh)IB}_OySX)anz<9~YQ+khZBXwr8ULh9Qf6cXr'
    'xOj}zD_83g1QGQopcnahcQw5vIUJiIWV}CiIT<R%VpPn(tmm!tj}+J4!{e-jOx8`GDT&}40&|x+q0X&o?12Qw(5*4nh*MRf0'
    'jQRDnKS*-(tZlme5O@t%8G$rV_ZM3)!~dEMBIYmNe79Cst@;jt@Z}hjF*<5AO^FVcNuMrWWv5`gLZkf1bLRL>s<d3aSL6>f7'
    '}NwDp<Y6Qw^Cr_pHpt=Zvt-Ur*5TdfC$^W_oA$*Q~0~FUMh^z@tZqG<zTS!Gq6#4YichJl^y5_|2!!?(DcYukD&5tL{v*Hy9'
    '`ij-lU(KW1>DLCaD^YMvY?d-!-`if{nP&+3^Ybp(+Cs1R8$NkfC%;AsFMMPnLnU=B($*$~%)?cO<%##bkzT(mDiSCl#bI}OG'
    'l+)+d7WOwetb0XLBpiQd^<8|yytGr1!BZQot8p|AG1G6nPX|s4LX%Z7^bqKrndK2kJH;lkE(e;ol+^PX~Qa>E$Y^_O`Fk&M7'
    '{x(BySD&<9Z<?^kmb#P;I^6juZK6e(k|HlaB`#b<YaJKPyr!c$DbQR1ecp1iojoaZD6T}&)Uy_puSjz{MX}SxA$bfEGw)P^?'
    'ZhAdeH8nZ#R6SA;<!+Hy{X|yX-9`%;$ePl2BS#87;qj>8Jbc>rAJr9TCIZ$Jbo-)sSDgk4yEmvayUbz!tRwFg}$b;9P=o8Ii'
    'AeO50c<2a9~=cUi7YGipdUTm!OUaZ+Z6Q7E&j3D7HNG9i?}%3inva{~aEjiY3<uzX5l7?{Q;0HkzI27B55ZyKQtz=-)nQ6L0'
    '*Q1GEq%lE3-5gz{WzC|LL&m{J2ENn6>QH2V?h*)mKD78p*o7fB1oNO%vvd_pN>1!c}8M{eOOL2hCEw%Mzl<=iu%b}B$t@^;c'
    'o4b1DMV}7_lI0J+8o$>~)OB+b1{G~+;CTUXm9kH3h&wS-5GVUvff!R2AFn&$7+#|_?$C~*7YZjUu;C*o8QwXj~VJ9tTs-Sm%'
    '!#9iteBKhCg_QjrlCk503aaLbAj>u<5jmLJ*Zz7&Q?gK`x1q?XCP#jTMRY3-A!3^)=FsU563%zVvkkxfvubp(MAb~RP~8KsU'
    'sNSagaZ|u!~pk2a&bo@x}wdo_zR`^2b2!4==7hpTSjuIZ7u$Se*P-s=07uGEp}C15J=u7s@o(x3AEspreki6sMjtxp*{rD2u'
    '#)OjzTiJXmq^HWFs$usQ^kd&BVwUF|gs?_z8$%jF~)WDJWXPZsijM6Z@g3<CLm$u|17y5(cH;T17Q~uapt}bUiPSoyhtE!v{'
    '0~<L2y_E@v~_az=8-1Y}K%BMM$_G&n6Y$LHn{pHLknEnH$I%S~$T7V&$Q+>Ky;A<~>VYKN>Hhv4^khZ4-4WE?oOB=zM3sfs9'
    '~(Plm(i^Al*k4;%>Vz*dj`Ww~mxVHBDaKS!B;mEx|4_$QA5Am2(!<J{^0d-1lIufZF@st`b4K!KA0s7&mw(!zmOyS5Hy+#kR'
    '%^n?O5v15K0|2;i-g9-d5909dT7&G{`D|iZerbgc`+NTu!U-hclCh3d5O!^e+c{Batt=~x6lpLf6$iTFx)+Gffv+%jBfTfx!'
    'SA0{qwDF`#;q0BZN%^{0#ux&Sw(<R-a+aRoo#uGof0`#b>+xxCtOZ5A>CD%n#o@%)b_rvDuNvBNZlFExz0+n>JsS21Bh>Kj5'
    '|lUmpJ<4kY}NWm}m!}O(^@EOR>!j9+YHINgwBFQ(ra!f)2&beNN~V>^iC8BFK|$HTQ4!7$?PsyB$#*(VWbF!9CC<@1X?q>XC'
    'h-|M+2|cCSp;4@3#~%uuE66XKFv6N&_TIs61l<Q5Sd6$Zw#R}^cOL4Y1EtGFuq+j0upA6YZ0MvmSBNcCS7CmZ_G4e~1rwWlh'
    'PrebubcD+SOe$r$9s4_?}E|1*D0uhL$(}VbCXKo&IbJ#y8VUD{E^+?JoMtgNUQ@Xkrqaei3?Iq%%=DR&^c2vS~oyIkU${K}S'
    'QqRuVT5lU5khrma$A>c>UU0I?=ZX+RodOv0!)2MCk@(o-TR`uVpnR6515s~5YAcg(V)AFn?rOe#oa8EVKt*{pSg{oIx9(G5e'
    '(NlxYRH1+q`E=8f^ES~Q}-ySc)swo;h{-W8BbP4)ZGqKN62UH$e|{w86UW~7ne2cjgx(nj4E_#R+Fm3Jik*=*iBnKt2fOnf_'
    'rO?cbHB0#KxKk{0-(hf%<MQsVs_e#b%{Bwyribhs?vvzBq0HrbgnQfeF`*u(>4%u{xufdz|oDgVA!$v7~oI2V~+cDW4tgY7j'
    'F#?W#9K46hD=rtOsIK>U(s2W__RBO~#t#iwwral3GuvnAyh9vaOQ>~jHworV=87s76=!td3jB$fhpm0sp=hxbXqQ%z27_B}n'
    'W*H9{Op=z7ChcRjM#UnKx4xYv_Ar(_+J;J={Q_wU+;`KTVbVGR1F@rs2iE`I1m5V{%&1e%ltMcbz8%pN!2}e4bq|^=q->QEF'
    'RpB_dBDRF>@*lh(tmv8m`0F7Tz9?(!45zbe<X}YT=z<7G<SNSCK+drx?+c|_<KAw*<c|n;3@N(6bRAlwXZ!tJwNQC@Up!Weo'
    '>x+j4E#c}`XE_lDy*>Z|N5Kv``nfE24%zMOdNsi0Kq_I_EgJ8COutkvQ28!E8avgMZlMoPn3*Objj4P8yRjg!FGdl46%bQrL'
    'G#)<Q^QDEtzSuRtJEw!;C3H&k%I>!8?12d|MS4cuMqS6+9U%uiopnd%?8<jWA<Wd0jrb1h$pw754`wO6z(<AXjsz2(hT3T+j'
    'M6T_a|WU?6Ax<*^DkClh7rh7zcX8hFUJp2H_U;~%~|#GQG|3PzLyrXYF%QF31kb;pz^C*@UAT7G*xP>evCFY8`)uhx};LDEc'
    '8{&3iHlk%GW&>CcZa#f>j41V2Z>H&~={Af=Nf)gbp<fY+ackuWyClW<?;S8zK8nrMw!<Fldw@8g}0YqCVn!6+k=?$V9k@&Sg'
    'x`H@mV3V;Xh|3N&Leiw8dsXCj8!a{$=pZlec020Mpj$UM4a+!CyNuK->BONv{RFB81{tRFUqG@8*x)@UEt@y3*~YgBxpCLDa'
    'e<>-H0`D+Zv4*tT#tT+H)pSf#zmMd{IZ1!8hih!hmc<U?j)Uv)TZXP!bZ#5*;f~)^HCe8R#2cG)LNUu-PY-kdvIN$k=9-#q<'
    '>fsh+{SWgkm>QKL1*zC4dCbXGNW6(>22ez#W_Xh@Y#)Tnt)YDj#vAXkR>aYJIB*6ZQHncGGLX^NBLqQ8q*}-_Y(sfk^MHU72'
    'xSH9&atQr%P?koVx*0K6^mpj8sX13tE`C$Z}HIuBqkgCrh*c)rB6390(-G(n0P+{08E!p0+c)YX)a_{4c-AR)5}y&39t=i(c'
    '8h2A#Ih<7}KWS6~o^}M-W&g}4GC-P;i+dD!i(6(qw?^zJJ((Oct^?W7Gq!(1qJpN++bV>%I)^?ntA4RtpXY>D%Sm%Y$4?@?`'
    'rAuj4y04^mE-}8tw#KX5SGc7$Tk%Zt#wbr7IibU)-2DeCCqYxabZG*Ab4zGsK!H!5C1Tdl7G}^Ftvty7VIcQqH(B%ksiH}2p'
    '2_m)akVf!w7`~M;Si8v---~dh~;+($QPcU{2K7GbMTeAnPJR3%sdx1N1$hCq4_=$){JVFk3Z%=w2;_*7t$3KC!8x(!D*rb8$'
    'qyhs4rvzRJkK`qlXt62BmyDLcwKJx^ygw^vgv~MA|==w#3Uk4(jH8OqUBs%^tp|YYFwn7kz=?7;>n9r+`Ed18J*!X-wa*l+U'
    '4@Qy|rl0RkK(>*R?a)=qgREOzFS$%isXh%HPKh7%StJgAdAVGXJiJ}+=ScLN%Qqh`ELeYi!mU^p0Fn%lk0b_?>lfQ#fE8$Lk'
    'v0jiyn&TAz!D@eqS04?+yt4F)3?Jw6C=ra<sXiEbTk0gnLoS*>FKcy91W;Uo`^i!`ZE@svCG`+9j+fObnrU^^3PEe`sb;_*j'
    '`fRI(TgX`M=Z`Hxer=v<u>9MbiejweXRKg!bIT|FxZ`Wcch%?$t=~AJMVqKwdw^bcbZZ~`+c)=*zE^O1)uZ|2Q*&y^LjrD`l'
    'Hq`827sb_VfiLP=(UZ`Nj3*r?vq>jpzUn1R;HOSo~58ruaMtt1w?LjoF!b3ZIoVL+Z~nc-BoCN_`n9^$r*yy?js9SJ8USqp('
    'KVg_|%HS2ly;EKA=XCb=MdcmW%Z#5NrL>pd(jmNfL@_K5LRF&5h<Q;*{KZ+^Cu}xWbYDPsg$PvH`@=_51x$s1qXOsw#j=Bfu'
    'x~^v^q~^L)r^=9yN*P;(}5an4#e7@Dva%ShQ82Qnc9Ohv98a`b)zbCpM%8#`MvUB7|ZjF)tRY{f|1%BWi9+c{}Fvij9n%QBL'
    '#BjCK6jxV_u0u_PGE?<*r77l{niJP@P5exipmLTpVFsAkI{@{t#S%U){rOhTA$WHEin3w*or85&;j(F_0Hy!^0{e5n$5@EBI'
    'd4n;hulEo+;jY?gp7n#d>NRga<|V2V`4brH&TiJ=YumiAJ>Q@fusZu)(~x?DZw>+*(3o%W!kp2Hq8#+)3E4aRd4H);sXVa3G'
    '3H4xgh|Ku8t`K{aDj6_M2=Tmz#{u%HdNphO^eN+doh!PFgyfIgtjNSgPE_v-i1vV$sNlf&vPJW>7Ir(B&U%jTdr1V-EHIMQe'
    'Ah2P*LWCBDaIjhawc+b3tAU+)Up%#|43VHgP(ML)McTYXQ9$-;lCGLATDyDr-%cKBI;xN^_Z_QNS*4>7s)n;uVj|9&dG)A+e'
    'I8Oxi}T+&(mjxE779h0}OzW&u`Fh4uM<z9Ky12RJnOfomE|xOQGqI<A}SynJU1mzSwhSPSW1q;$=4*jU-Ne-4$aNvCM7h$yz'
    '-Hp|wx<~Bx6i)gC~|Narfqo<4|X>)mtP{!|TvB}`D(jR#$reaUv#q^mn=~<s06BG(!UxNb=nU!YkFlV!sL7VZMn&SPr0b*n='
    'v`WOwPIpZ6>-ZiRi6XTDT6F}6F)<@ar-2E=%0Xj0L|ulzl#_S#T3ZtOCjei`s{Ldqo!Jw;;~*Phw#RFe@frD9b*0E5THy4&d'
    'l*v)2H3TUAx)#AW7mC$!_y*PHEh(w4$k6lU2|L%`Kg-P_@l8jz-AQ^Sop0?aYT?pHYOrs`XC;$icC)oY`$1%XIre{<5h_Tk7'
    '2j+Z}xXK%UFy3j<iZ4bjYtb{bk$T?3H*c#JcJz%Xu9*G@`O^j-)?Ye6aYl0W{+s%9G;ADhJ??Pbbt|h_u2SyOkFpQPv0sV?x'
    'SZjNy><Ifs*6j-AjtliLuwS5i_^hy@-TtMB2E>z``jg)(^Y)f)+Pf5bohM4O7TaJy@?z^6_7C9e!dK<WIk@fFeY+*u@UombT'
    'C3L$Q5NR6ph`D}a7zsl?m#&~yLM=~l|Su15?KKAwaP-hTjN4Yv5O5I<;5};oy`8({TQ4em-Is01%g@?Fbgt3$*H%i!7T)&O)'
    'XY|Yg?Q)Bx2IGIwY!lfpGi3n=tRkU0_yfFCz;+&)T$41KzAs%2OT3g=Pnm>=^q~J4MI7B#+nY_-)70IQzP~ugcXA*<MzWS?A'
    'Z#Zd9Y7bu6X)E&Jh(dU)Shk;-}=o7#)2E|Ay%gdXi@}87_p5ulK;c8uhPS1yiR+K`?7h;MnX`{jZS`POO#8W&nO7gEeBNXA_'
    '*0d(l4o%kfWRMZ5xVvw8CiUN>rOrAA9f2rZM%5Z0$WEk)-NRn!z1hKv#r}T}Z99wTh`*%?loT>9&U6J1{>$jcei5|M5>amb&'
    'yyHu11gh6%?A{ex@C6U+gtS}0FHnfSAxUeMqVniFr2%Dgt{%w%?P0YgbLw~5u7T!WBVb33g`fm7AAe?hC$_ON7QuE=$yZEA5'
    'MeR39_0(Z~%wY`a@)a`5(89eFxI#Qd}k=}k#yk2*LEF*`+$=!4p#R&6_d7RO;C37)lx>a-lDR~d-VQC@zp^nJR?uk2HUeuyr'
    '`YWY&^Lv2Z?@W8e=(ZgdH<6mj+-)<G+i~tY`3Yc&i9P7W0@c4|;KNY35dj9NkbTyf89IxU!U9<+9K!A(`UoV&W@^ulB;GiNP'
    'KaNxSm(pTtk-IR#JOful$??cAxh|uPAp4hC8Lr7JaB5OCLqP$T+NZUh_VgNvO0D_@Y8)KbnAy>n&_QSvx&7<u@4JGI?J|-U7'
    '+feC=ntQ!cWJ4-KMde>$QtXpcgxR?GT`O^Nsar*47z`PsX7s8XiguxZeH^Zp7w2b+EP7$`Tnvl|N0<dZSPMBUY9NG`O`nI->'
    'lVcPuX2j#osAml(aa5Q4qQ?HQ?voUw$R*_yR5Zh(LgkO?UjHE~Bh$v1w&=psR81?MsmGjX%tgmopfLg`zE-?lb=9!h_n>FLa'
    '2iMrsXbEzq+2U{Y`-*5|&EfMb<U<Ykxbwh32y}LL>-eQh#+?%JCJyg=bYb`(C$K^uEfX1rm#y6lYp4f@ZHer}W!r#PY)XlNf'
    'PSarz*@%p=j}6S?z#{ko(XJ;e#fyydG{&e$;oSC;(UnKD3j&;!MXg1k=$RfFi{@b#{F)<fcsg%6bRb)NsG_4y!Hgj);t`&c5'
    'bMR9>485V3!y7EesUUuCxOB_h>CAv;bfi#&S#RRmt{R(#xGQJ*@z&s(SZWG>EaKab481gEKk>8))Q6KaPa%a_+j}Bs_O*=Rq'
    'vY8>*ZBdit4pe-eZ~`GJ{XmDQv~+^nvCK*D@31rJXyBP;4fDm+*-<Nz=Vkx5Q~Gp3c5G8A*5<*VcKhS&hnwGp0lmo$V5Qu^{'
    'BdFVM;ysLN`{5M}!?r~>STm^4S6^S{07qkxraZ*Lnn6#TsbJOxYyu~I-oIo>AY5x@|62(#LY8Xvv5A>!!p%IRH%&^hddqDIO'
    'O`8=HD3K(;gx%;jGK(ij+fV%c^^+eygNnx>Mg+rIhG)TfIDFRMTb%W~VL`hE5*U9Ah?$ZNYVg@41GDaPF7%~}P_&puqL%@Z_'
    'X5$_Tq1Wc=q>02;Fro^Rk-(Mu+tf_iRx3qByH=ixKQoAw1f3zgWi;lSP=@Qhm_*u=6v`mB%9X3K4|hObp%1VV=(zFUIr+oj@'
    'Vz1HVvYO6Huk9S^Y90Onsp6tvk{$Xp1KHw*(JJ1D2=6rdZW00s<lpV3Ov-(49-)iB#t|xBS_SvG{{Z+zH82xD!39N1I7T2xW'
    'Tu>{aqTN5qUIcwAjB~r|t)}ccVMfodj`v{#P{(8+0cYSR8l3H7d;@N3mB$>8SwrNyEV!%QYj|B<9SJ{>ChD;H^fD&~#e~xCU'
    '{ku#H9~+GWk2vdr^O$<;8*87Vc-sOE|WoH)}}q4rNa-1$B1+|+fG{avjFV|yp?&HQ5Bg(1?A=!PyeOGTZ1)sL&mjzW(&MHS!'
    'nnR{NHofnaVI^VHr-60NZJEIfVxxn;0b-6<Pq&n4h<rR{lq>q4;5j{E<1$0ooWm>8nn7Sh=wHe^P;|k@h$kd7b7a{bvn{f6j'
    '93iUn)_S=1KEy+dA!2!3i}q`t!9vt*g3oJ~$WFx-mxx^|zlp22kt=%{oI1#P+T9mi9<sBtpqs&eN`yO2@Wxq6fd{oh^Kv993'
    '-}HKKVBET@DjPQwPH9Txtq7**?5Hjcz=iIpVz;NSk1-GgeuR!a}))J^h|mo+X1+wgjpx%5;0NuZijBG;On(bBLb<~NnwxkC%'
    'TafE<T*-qM{K^Qn-Z+UbjFEhxj~wCnrm>4l0kE_xqRERt?dWr?C~O``+{=rW$>i8Gh}U5<vZza9Z+v*(Ooy4z0MJfV1Z7oTV'
    'WHwKmG(2ph}D%0x!jmuUzboc`#VJBo4-$%sxNJ`bVb?Sdr<wGCR*vp*vpZ`{vF`JP@!W|=$7)xbN7hL;5?34BAVmN)b~Ac85'
    'v>6T_u^6L3K85R!JRnfQdY|@XC**<ZrzYAUU;~5!M!>fiubPH#Y=gf+ZH_ZOT--3>^U8U}5b*CmC#M(o^MC@dFLmXJt!F>9T'
    'e>nAUyNIPWX;8!*x?2BGd&=2}VIlxNKRs+Shup-N03ElYt~TfeB8GDfk2>H!8t}Y|xnkpZF#NTLKAWMw_5}h>ItL@s-Pa3$I'
    'Qu6!OcR8Av0z`}EwZ0mYb~9BF`?hCfB&2SH$pvb_sa3I)R%2$yyn?On;~aQF;|Wck-gQO2U{t_7o=O7K2jal*=YpwgcMl7RX'
    '>mG3N~J@>QHU|PnaJ=GPcK`-~-ICtZ_r;u>EAh9U$R^*iRqPrp2qmQU0iCoBLRwC1h|88I>GSrvYUgL+gNeMWB?yaa)AU9;X'
    'BxWDzL`ek5j|=zus6>2mm}=5%QDrs$iATQv7uo$uX_yCgM{LG$V)Cbx$+fWevU#SnBPXYq6&?i%N4uk3(+qefjmN->DGuf8$'
    'n*l<)BP!TlbZ>Cg2y=ZH^xIc^itAB?*JbvrXEy4)L=#SIlv*S(OkEa3R`J*ykk(7E1Kf13?D3NcD-s&F{t(w`S=FV^d!mO_r'
    's|s{~;Aw?4u&lNBm<c2;O)N8~E@bvjBZDf!m0v|PA`zsM;ZOCh^hkuW!xiry7!lVUb8aIBO+oBdm~v8LtI|+03o74KJu*jbC'
    'r2_s>t(IJ(BC}U4<f>=s)$IsIfaQPFHAZizN$O)&@FDve3_ggVVQgj1+2_qZClOtcGNb)@-;V{)$YI131xhX0eecj2DM~yzc'
    ')0}9`KR}Ov|c!+ZcUJ+ECs%At6XvV|*JqxKrf>h~dn&t2ptP<@eqDgSuzQfQ!rtBVKV`NhC*OS<$Cwh(#0-L$<5mVsZ5v@tP'
    'iM#EV1gL=44nk!|EVdDrSg4}WT#v^q2)3Rz8qNeP2@OBDx<&E$|zJURxxXAelu);B(Mu|CE5P}f2Bv@FQHBAA?*7og~-kJ-F'
    'tC|zSjJ-Q@&i3uNQ+$^lvJueUboYf{8tm6daUKL_^buK(YQ}W>Em$6Eg;)BGmN<dqPF4<}-`I7fg!fszhwV^~10D<HDi!1el'
    'aXZLw3CaXrw70?JXl$`bR-$lG=311F_lvd%++{&nO3UsqR$!Kah6n00p~l1prqxt~7N)te5>>|dXLH)3=jr4oq_7i%#lYM@z'
    't&#uD$l2j*tAkKrKxc;Mp%fk2h*u!x+X?=&V1Ex5ZEg}6}fujuJf@E9SdeG3%F(OQEs@9#VRJ0^$|0tYs`t@7vCs?(V|eqx|'
    'G|Q!RN^lz#VT>FVRSF_MnHNr*>!;0gMzsmpg|>0b@1sd+8Hnt<}bIsDuRs%sS7ke3vpQf3}AJ*8-1w-qW-uz29a6E@IK{o-+'
    'KlI<PMfg+*^Hn-;VzLQu&I{Ij&SyW;@6VoxRt{|H<=t>hKI-^#7^JX=zIQZXPY^iOXy;rk%96HcbnzGA~d6HGscF85;(gSqp'
    '1$HhRtq6#TOodEu1LvP7!sgU_u$$87GD$<8M;{Y#9$~T4{zB<x9d$QRfc?-Y4XvJ(?ChonwO?s(9VC3IbNvs$tC$pXN(D@3g'
    'T9<-m)BE)Y!Rtd#uHBSe`q!?$q02CBXSL?33)C+L^TcaTipyeF%620~?^zEGu--UFyfD*az#w@_(q<!o<H*%7&be5nOo|d?E'
    'lQN26zZKadeK#ie`sC{kwk^xJAh6SNNIJnbo+=?qAS~lS^Pb~DP8{x-Vf+?1^H-Q&BJecm6s!<+Da=tHl|SW(^IjPF#g5Iy5'
    'nElfL<K6y1@1JTb#|Gy%3dcj3{Exk82CNy&&J&&u*rJ_~ScS0fJqo3k?N*O}6EOi_i7BZgN)_CdZvAKNEaUAa+1f9!728Q-_'
    'FQUWDWFbH89K6(=N!>q3%z{&x_&dQ;20<ns@=z$KwRr7YMA7Rm;NfBJtW&_|rBUV~nlyBLlm(C)?y^d30qrW?z#2~(Z6Fw#h'
    '~uq?ioar<p}?v}Zo)t_?s*|Z=!{X=F0sZ%vHu@iOc2Py3t_T9X*SeHVRUcEFsmlsQ->wkwZg<$SR(M|zvSOtSn$Tfa!J^#uW'
    'WT-(<BL=LI`61jQnp8t!i_MrOcdmE!$*6~5>FJj-v}R7c2X%!V=x&;D6jalPTX5dU3L?n!yNmkefjk$S>XM82L;;W7X`g5{5'
    'fiXlYg?tEqap746sEyU;dt68m0IgiFg{HbqJz9bzbnJ1r-cv(8QNMfrw<5`N`^|>EYNm*!j8BW#7kp^GH*7${DX)AXyD%t(@'
    'Hg5yF{8u4x&evDhTc`YYeA=>^wD8JFBb!%%ps29E2U2D+v<!#$Wtco7#m<8tBY`_-Gqf>&>aG_Kf+!D+fXSodS6t1XMS?==w'
    'vRF`-Ryq{F_gMl_=TyQ@{Xf`>2XOvY{UJg9o5l9#^yG^+HpGLYoZj~&*7en+Lx3|72zlwmy7-k_PLSH5s;i%s65nS)|Rh@xi'
    'm+V=$O7I)vwQX)+5C?xaDP*81Yjw(5hx@x+SH_?w?|0~{{RKWnh6cR|w=GNHUI+uoCX)vN<Uzb&b+%)(YtjCY>u+v%97Q}vR'
    'Jv4YDAQVMOow*5X3>4V5u#)bf7z&VeTs}SNbxfOlXYb68jop>%0e|1#aR(Mfc9nq>+k^nyWdjTo<?$o&2Gnxmi}t=o4%HX)4'
    'NHv~CPG7&%%jU=qcm5;&e*-5I3ws}1zWt&59l9w>6ioAe7mYNKag%M)^i&=%qLzf#$6<fZy%Kr{V?5}e{XY*_#``;*08RS@('
    'MpbMa=6i^j)$+8QuyO>ic^s^Au#lft^-I(pqDUoMk^8k{~3(nA2ClQhKtX_lhC923(3sl-gvBJEe@Eh2>k};S1E0(w<utYq~'
    '@en|c7obJzgBl(lluymti^n;RPqi2_{e@g5DhLNNPQc7<xcS!~DbS}T0O`B(fD{4+@Dr&a^TXVPcu**^{(L^ZyPBgh`C4nA<'
    'ge_!(n#Il8MfuQ}SV9`p-fEw`@qy;b5RR8jy^O{JpShM6VuAaRd3n%~$`{%V?uBvwBw62QyoFFDuPKo*u#3r}Iq45+PDhy7L'
    'd4k#!790|@P&lDxg1#SyCeF8yk)<t4Ca*i`i9c}y=lK}mVCC1t*%&Zm;DIzxO-?OENO7ooPA79X{MoydpD&hjbW4FXs!dwsl'
    'rng!%7sL<TfhUMo;Y#h{4dAj%`@cOooN`{%p3;(c&yKjgFmQ1s3#RK@BafW4bC$&yN000Zb{1KrO0^O(I<FJZXDfBUTD|8{K'
    'I>vSD!>N6I@4r23_)$=`pp!#lY1|yMsSX61lIK1&kTY-RufB?fJzT{ghq2DS~VknXhavcHW#{gEd}?kvUm7UhB&OIFEeLkI;'
    'num-3LWQAE*xNl*U^TG{=Hn6+$fn7%gbCa0G|A517IH3ETDUqL+fx&EQAzHV0mAi<>`RB>!C6K?|jNm@F$6&mlsWkH96<(qd'
    'yrm{$G-XDk_Gqpp75Y9Lz)N|f-?BKRRyiZ!e=c14szH{fOXPS*711v4nNY0{e9&M7+51dR=Q3*?MXn0n*&8F}K_k!xQ9lqc@'
    '(9V!s$s^mvsLE6sMQVsFq$va(Soyud@!T%<Da&u#{SJeF4Q4jXwp1c<l>_HqBpa*4O#?v<j3^-z`#RkeGo!novz7AO=hUOT-'
    '^1K5NHtYsBaI%pR(^#iK<9inqh312Bt(HrN7xJJ-Ga~A_<iGAos#3uTd}9KD8<M#``u?^<PiKhAwRjiVV{RADseE8e3nbTi8'
    'jTchs=rbmH-Td%a7cWx8sCq)mxQt@+APh^P8wd=cQyRylDT^5Ne{qurmCyLtJlc@27y${o=cOQ*RAsfr1=?+*IgA1ni%sr-j'
    '%A?WsnPkOm7=msq-i=8O)_(MZp)Ud(_Vs?clWY2FsCBC)_4$P9oUrkRBgLgSZx#pGJ$v=p*jcAuyXzFlv!ymr1Z|HH6H@D}J'
    '8CY}tZD#X7F&91W_+gyMr;oV(HvcQxXI9(CsJPC@xst@Kk%Qh$-QKypx%q{VgFuoH-f&)K9E;c5MI=F&4?4n7dxebFP>#g@>'
    'm5VK$^IkcKl%zs>6j02X@!$ka=p5Uca?s`{_TYj^eBiYE$Z~6v4N=YKE@VX)<orWpUKq-;mv&@l!cegtX-$ex`{w5&7!Anx='
    'xvM?%d#rMMRKcGX-hLd6}D-Ro3WlUiuobGtKo`!b?K4Y`yTeW>SOMy0TEvD8_6)D_iCdnpCOt$<{|fE-HE^47<-J1(l!`dux'
    'tE-Ay4ow7MmRa?I70_vk^_>k9ed#B+d4JOPEE!L%gl*=R~+zy4Xx&RrJcVl!ftpRFqZr_0Qi9yq0OP0=3MBM4>&M{R9s{6*<'
    'h*TUTF<lc-k3e3Q-;)0SD`V>6mmIL4VEGwpKXL%thz8;$GkHY8TyHXR%cAWY1Q9TYOc4AP4h1W>)InuDtll6XK|IopJ(QsJ&'
    'H1@6}BF99#hJ^^)aYFMy*@}&9Fv+>2CSpWb4&kUWcQe~y300GLb0+r4MCv@}3vBYQl0ssI200dcD'
)
DATA['g.cuts'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;bkiC{#^h7Vh@GaJZR`JzbL1y{2Sp~GLl0^nSnZMd!|A{c5lW6sW;?`;chTAAoq+0B'
    'yY5f9-p^ejTgf#xZD4s*rB31F7&Rh^EHVUmVpcQ9$xOgODyUENV-za=(BlZC;EASsEj;dgU)oqE*txkxPHh&+%gDXt95|m+t'
    '9iq0XTUq6~x8R@H}nx+C(U=s;GQH=m<Wq6=m_Xe{d=!dM;&te6P0h&yIe)Uzf{rAI7Ss?pL<Rk6zo=tT>g^9z;B2-+1c#&eh'
    'HvsS>_gOD?;f+n$w)dg12g)2+j9{*@SS(`O(H@>G{2@|`?vpNqJ5byTfMtYC>?H*sib^V#Y=Y)dx5X(y%*SIBogiD_&xBC_T'
    'H*Ia^_g9~78g`vuP1KRDW|CRii4$2N1khfloN=|9iQK0V%*Py9gnl}N7Gk|=8$PCwhOK#-s_%2NMWh8J1z>lA6Q1@RQ0+Rxi'
    'c=Ee%p&oROa(wX8d?*4i(Av(?-`g4e<5z#b|CMh}lfn1QL3q*wlh5Z0dBpUzn~oU>G6%ZVBIz|P5U6SwMrtLC4bC@pTd?@td'
    'X7O(bJDKVHdyq6Y`&B0>%<PC#~-MZR7We*Dio8La(ynGJe*JB9qU_PqNE;>iN9bbmWZdcGL{tRP*iB5rF=63GH`l~=T|kdH!'
    'iCm69cEZ@eCtySyml?ZG=%bH2Q!<SoUYWo&C(;sZ;O0#cV0maqXCjo+8SlFI+F3(sOj94ol|`|KLzsD9_~fe_nc_#rB^aCei'
    'LMfLyg6+}FirV7!gG+5zZk+dMfsFLky0G%03ZKl%Zxv~M=bLAqs(s=8Q@UcDY-)j&{cc-Gm14`n9L@FihnBqBJ(VQ<P0GS<D'
    'V<|*CIBr-v|Te95HPw<fMWA@BbVUnRHo<=d`%a`y8MnlTxbSj&%@ET}e^v(un*HJ#G)tJ|2*&y1myQpu;_Pi>&^)PZcnPK=@'
    'O%VsA{$QSRWE1eXS>f6lEnDOw0p%0BmBp%3pw45h6VU8-x<dR9=3m86{d<}HLy()9q%X+(Fa)gCN?@*m>Y*BvVJ4=15}MZWt'
    '!!X-ao?{EOmvG*wZ({B(E?`Z5l!nQDOxr~oI1eD+j4azMJ4<Cy}FE`=7s{|0DxcX1Xr}qBJi+=Ija~~{`|Yvmdi=X*fid6rA'
    'l)C{MZ@wL+*bhvMLf@*vIN~QR1TT38XM8W8vF^8LFK^*H<=M6QZK&@QOES4E1Ge@!w5(N$bQ@CFL-gcXQFmtT&koMMdsEMdV'
    '74rz7StIxT<6F#S1rOajkd$P(?2UG4wF@3V|6RA~*q#Q*~&`;R*G!6511R=L_-DCq%s|Kq=}lQOon4O&_krS^qppJ5Nadpaz'
    'f_~Ftzw^1a#mM)ofBIdFl!Gt%WV*SA9ODXx7X*A(Dbt@weS`%ahca}%Z(WanCuZL^3y!AkCy=(o&82*X(O7$dZ8W@3|+OH2('
    '>wN5~DRnHkt(u9M)Z-XPq^y?kyJf03O)mSW|DJrCE5ct|a4MrSu1^mY_e_f;6bCX6cf|Wb!?c(Zw3IwjOn=Tz<G!9orCzO3k'
    ';n>WEwU18`xS&GoC+%5ifyX!^Aph9gLkc!acei0xVZY88Sc4rVz+s9w>-Px>@{P1Fd?|eH~fvZ#$l+$5-Nf7DskU?FjWJfLs'
    '4!Bgp=33J_H3PZsP2!mj9Ppnc^?mCg+l1A~lU^a{YRPUFo6*JE+BdDy!Ak0`)QfxLo|0N1;(VY8%>7Ml|cIGr%s8rQ4qf!u~'
    '3GRZ+ZSP(Mn{%@SdlDOuhgyB#B20me0Uxu$aB2xpio^<z$%#y8=Belx$bf8!+d$~aReMO+MhpEgzzLSXRak^_tSP2xuD5$?a'
    '~<qg5z+D*A8QS|@-PiP8T8w#%PeuWrdb%#jqn96Z1wPT5z-+?QCu6BW=8TCQ5vag?9u7^Ygq-Fm@OM;{2bU0Z`{QZt!gxFYv'
    '%725gs*3{v!7H{$yCY_p{jkz_gfMdj0U3`B9n%8<3r|xkSc`cCQx7uHzefz*pfqFW!?Q6X*VlLKN5s)49dUQNfuNBmFRlGzO'
    'Pdv_8Qaac76&d%HL8d-UvrQm`P9l%<a_MSxRKNCr159c;O+4AxpChSZ+ezyNOEdSa?nMa)@Y2FW7bs*JR~B&Y|tML2Rw@|Sx'
    'x5BD)<^BjmOKSq#In5Fc@QY_mhC^p|r||{YW>U?++KT^ZBJx2IMHouQNJ<-vdg+&e$es9*m-sf*QKjS`A|>E36{71al-()6_'
    '__#zbmmE#EmeeNzbV2#^Aw@jD4C^h^pA@fKVxCOE=e<7c;tB?yB(D#X!_+0bUE?n>4_#b-XKV-#&hc6^w_k(76&eTYRLg}s{'
    'w-DIt7n%c5fDW_10nU}bFQwmbAWDbi}c5^}X0D8NTeqep5!;O4xJ(YNqa;|bssX4}2n-Y!(Rn36Q=!M=E3?A<qWaWy2IqwI^'
    'NtXg-WKAN{5-v3B3pr&^&H9!b&U^7%w%D#s3$<g7l1O=8X1;Vum=pAA1*K7;=+uF-*24;g|8Yn?K7do<8pMu8><;o%IqQ)e+'
    '4!Va4CqiX!`1n^4AkZU|Mob8Qxw}_v~nFXOk#xP{P;0ECl8ITaZ}!vd5RIS93P6-*%XahM1eXb`Tq5wUKzx?HbuG=zIBob@w'
    'fV;CsCb=>=*^pzKglS`*%N~$Pwr8mlT7YYD0Ua;IvZHH|GuYlQ5SF;Gvg5S}ow}SkEhiTCza!_!MKf0rY#e^q355?3=5?nj)'
    'R*-ey{^)Us`v1_dp(CJ{?M^RNX5>g;owoo0N8jQgB5$^R5-MetoNzKcRTK;y5iuVJ`L7CAAQ*q`I{zlF~=!R$SrnIdWE%16K'
    '>SD9f-GD|gmf;jIIi^&aI)8zl(f66gmZl3*H7?m4ie?P>B!smM6#@%tf>8u@9K@3Zfm(+ox4y3N`V3#PO%|paUC&tvztj4~g'
    '00UscJWqN(dIFLug6Eya!b40r<$ajzY82k?gv0rfHRpF;T8&xf_PBW)C4v#skSc}e#Ng0IX#wRLXmeuO%QkUyDs}u<{9MGpr'
    '>9m!xnhESJ(SwhuWAurk4z}Jf)|x&tLelJuvx|6#UDGBVF0jcCr3l4a4SZR7DPG53}ukLdSPQb8Z$|4$b7NwmbQ~MFlN#u->'
    '*XRLP_PM+ql<YKFvo=ea4`H<Wn-{;d3{z)9RnasLn|EDvCp+`Pvj3or(P^0h+eV1XwtD-zWGHUJY#wkSR=<iDMC2=M5m2$#R'
    'kc!;*inCavL3T(ZHE?ahJK;IHj8PC*72EtKKuh4fCHW<lTG7|6T1%<l@HlvoVZu<Pn_WTnG$M1fgjmUcIA@Bwh1SIr2JW9vr'
    '#uxkuDTDbDvH(}I01fYifHXw?r5Mcm9b^Hp!h+#lTSH^UOR*CV8t(FePz|QT0AHpNeL8+0FUM(yw<lvA{M6`y|YC45Yyf30L'
    'e*sIZJ;!7NUgqgZW*%<{EQ@yFSCujW!~7HgCpDA|tdLQ!v0wUg-}N+nAyOG`GhUdUMU%6xa)8RA#y?#SyaZRWM)kzoeNsL%K'
    'V{39wAS*WTJCg^_P4|N9z3&@A?s(0=P+OI-aSdH|I?-p1<8bT41qpG<+rF`USR&^WJ@nq2IDVOI`r@!{45EUSv=IC(5{P2&o'
    'sb?QW|jlB|tk!ICB$a+zXa0o!}fDb&6}3t(H0=4z{cjj;6;F!-)R^B*cDhvB@q&yPv?HiOJ^X-T&QOM2gk~55WY0u<lx++p4'
    '-a!Fs`xi!`v_a1F2HLYTW+KjsSkKQLdCccDyYn=sV=e)VH~8$8d4r1@NMfuuNU`V-K4QfceW+tXUABbhhl-P>8G8gf~$K!?&'
    'm-<m#Sja7XoT(PT)OQGz6Ta2|Czj~njGxap(NKYNY4KNqj6xpr_0jlF846}F~;@VZGm~rGPnylq8x>c(|{9a3gUsyjy5@sg|'
    'E6(-3Ws5;m4WeidXy-t5wCX-=`EOu0nNtl16Hu;Y--P{;Kc(um@qnoKuC|`GTf1Hq?;Mzz+^78q@<l~GU1G4yqL*_joK7ljR'
    '!*`a09zP;EBp3Nj@e#LYS8(u8e2ue!AH4J@853wk0C@sM^DR<-({|b?Y8oHIKAlDm}ryaH1GoNJqPym;OfiFExFPp$q`l3rH'
    'N=JxY*S*2V8B8<U~Nrk6nDi=AXo6^a(7zv;`3mL`9=BP}PsJ80P!=$?Xi!w7{OPk;-#r-$agf!dEAbo~=&-V10e38F3(t*(D'
    'S02RKVGzAmA8hnC<rpILEa=2d^KVPbM@rX?y=c!I?xG;leWzBvG76VYebKild|2<h&=9Emaayux*d185`STjs<NM&wNZ)D1$'
    'hb|3aebIqIZkAP=1D)OE4b9e5miI!WtRc#`e1DJRc&P&VqYCW(fE(#)z!$D>tg(>5l*f8j8G8YQdJ`RaRe`Q1pC{BFTRSv!g'
    'ISaMEEQC72EcG*UXZ})0uxwd_k(Ne%B3^sBdKKUe<;DMRbfH*qY7ujULFw$$kT!+AHg&ou8zZ2fcTg;K8CaCP1f(esAH!7#k'
    'sf5*Pcu2^uVrDgQx9x4*5QP59jIr4UIg1@B6@=En1dZYjyr@{x-dWYpdy$Z8lFNjAK84nUf=UI$b`ldcXYY1S!#6Ja?NI}K9'
    '6h}h1m0IiIpA+e~(Y8vv)X%zb*>pN&@7wMvY66J^af{QNsA#;h6D^inlHJV+~tBtXpNRa-EvLC5M0_ZF0mDPQzsrU#So@7(h'
    '6||2aJI52kmko5fCKBZ{z&tiM17U%3i63l9dnq>>YGcS@%w{-$zNBAJj9Z&^*}^TBd4Yv>exWQ`l1{m0}b5yqqjx+7`6fLa!'
    '<8!q)>Bu$ui=uypH5lrA2SsZ&}3YfM#f<bxWW5|*oBhXaqMVCRrU=ad8cO`^JFP5Awnh<%MaaQf0nqdF@Q07_1s*<S~jY=Ti'
    'G3)Xws>&$V{R1ri+atS9CAxZ9%GG>vs4@|cb$iNSw@#@cUpV`(H69ywaXS`&CGGeqi+UH{mi)+pO`6JIW|Q?o-5NTaFWqT&e'
    'AW!}wTw=9j=XrXp&1#q!E+d}=O9iz_)0-7`T8aUl7@n?Qy81mYvt#uk|7)p6qh@w0v9AF|EHw)N#;@vQ%7eb$LHhM0C4kQ^c'
    '-&L!GQQh)oq?w^*>8(u<K>!5pCi-^JnrQrH>mkRqhnscVFK?0saz!{*(Jl!Gdi3Vzp^x3pJ6~unFVkdNk2D%^%9E`rrIh<C3'
    'J2<`45j2*CBIIRQAVOA_@Ss(imfahK{;l%E$K@Q`pe8S}Q<6|b<{<@}=r!jc5rnR_?4|Mq=$g+iwcQ~A8!y5u~0V8S2*387U'
    '@;(;WnGk7&N=K0o@O&>{$&e5X16SnujzIpa@)bqPzM7u~2zwp)+#5#1iszFrwQREcdqMjt?Z%8gmvdnSM*PGET=rzmKay$yG'
    'Ln}>*5lQ`KXuBSCe2RZCwZvcpfdRS3h17Igb~<OzFN93YG%1CrYc1TImk$lSVgZo$+&Bm09VYnK>Z;Jih<-FSWo^c-3Y(<UM'
    'F0+1R^$TrX<oq==pbk5_yJ5xG;(|0whub=wQqlfFt@XvZ*_1h^j$f}NwyJ{O<0mY@H+m6{=z6QxC;R2U%?~}6;&nh3IyRg_D'
    'V^rIo*^~qmt(z3*ir)z50~H66pWy+!*8Az8y#l_O6k|>53@&m*ovAKzhijspm9{MG4cSZyp(-R+!gSN;g%#6Miu)z^=vQk*4'
    'o)&TP{H{^Cn;^Xj8@Du*`bbm#$`SN~S+v9W!YZ@(*Hc$AWJRo{lX8Zo5If8qFe(~W{ev(G0u;#TmHKeq8*7_2Y4@`dO#!jXh'
    'Ro`f)D8sCk(kJID>M)@`K4nU`bI+)#75?un`-D1QG7<-VbdFTjpsTRZgO+rJdkIG{8&f&=RX+@xA?J-gp+zr%mAE<8S)YwM7'
    '@8p^=-Y*k$gdp|GiP$Dh)5&S-PG{$!29elI$P42(w@c2ZfFOh2(yd8Az&5;}2ScpT<Lzs?hh6S2v=A3%pWvQGn18wT{Lv`{<'
    '23iHn%%!meiHQp<y8#}F_!QUs<duQM&X)d`Ko4nWqb)mgXP{<pOLD{HdNL`7Nt5u<eKGvGaCR0u6FuIe%IcI(IwcQvD_nXvd'
    'g9|lyGCY-VRhCL#EBbs#r<@%<F#D*q*`!T@OqntuVI6O);9>dNIPmk6RU{dh)7fzOk1q4+8Hxlm)uPd+z}O^Mdq`9l`c`T!U'
    'C5(T~qSGK#Xj>Ro*>dvdJ1)>j9g7{F`H#mw`8By-LJ{oW9Hhn2u}FJQ$x^4^L4zc>3SG*JgVUO;IsN!7O(q|ynjK$+d@g^oP'
    'sf2369D~unzJr6{IWao&22NK<nf}(4X3+<9Mz<(t$KI8b?=vY;uA$Xuc>sGnvf3capEbhGh!GjduLcu_o(e&iTL*`2Ca}Fg('
    'cn-NNYp~#(4US^q_@X8(b&d|@>|CUB0@{SiMZO`H*p|PkB<(9$Ee#jW=qPFjGU`j{VtX;jqwRE6A1QWgjJHu>01GuOGyHI+8'
    'NkR2UN7rMWt?SfIE9|0izLxA1^YwImw|vd%Xi4ERU_p$qg+TiV^mT?CiFZxkpDTL(E1;--pLa6hU+|EqRuj70UrOI&}`<X=b'
    'I>968sjJ8UWhsJ^j-N`QawUE{Qs8iYn>1srF7$tg)ZOpy1gy2+=|5$Nk!yP@zPn`NEiN>Upz8`TNu5Oab>cSIyHW^5(`XrNA'
    'gT#n;#_VL{jYxzo0`wqT7C%{V3|%9by92a|pk{|G`7Pk?^2b#8@{Yjuk$Run47%sSyIX|g8tCGQx*J7_Vo$`Gs6I0mNDdXm~'
    '39W)ow{wDvFvHX7Sr^*dxVR|+{yB>0&cun6zZ}Vojdf39qZJ4(Wb2elWr34S8_iveNF=X82FRRYqT*AKsF%#G9vdsWpw4Kix'
    '7bV&GX)|Wsi9uVsM2v3^@WHt$37UegrEuR<M5HIu>NjaS2uPOO#h-=M)KC~K699j(W+Woc=H~DOCdAg|*4rX$cX1Na)guAvn'
    'B+P(C}RrT5!%hd8@-!Z>?`+oOpBWb3R8iG)ntSxK@lEp`+YWL8U?76VJR55=7YohpwS#mFU=g4!IB*~(V#S@PV^y9+Vf}z<i'
    'Z`(=nY~5E&GSyEi9p9#Z=j`HeOyRD;3DYIJ2l5a?xx7forhyz`>8w^UFY@Z+ZVCv=N}D=<l;;GZl$7dLa;paSgoH#Ja`X$+O'
    '-U)3EaN(oJ6jEp07#%#j7|GW!O!aF~de7vtZQr{`ntj;rLlPIa36b{ylM{_Z|qeGD^ydEEeLE!ew}1GOCrt5b~RCgwO6l;yf'
    '&ASOO?o+M>t>6zAL;!-Nr($*fBGjDQ*wnCHYEeAG%6)!B(c>k^X+6X~r7gvL1$cWjyav&pDGN2^+xAO{{PARrwnsf>TeG~R<'
    'iQ%H$#aKGC9u|x$OE|~xPXTnl<v)T_cTJ{*6~zd@iMsYFLQI|qGNmI^%-U>!Gfd^ctcRGXSKq&*ZPy{zB1dM`BikRf5p~h^s'
    'TauSUiDBR0qREw3cIe{<sRG~_Yxc=+U!+jEc-_|YT20$1<OhAOx_yFY)p)c$>z2dIBq=J%z7+Zju=7vKkaENe>2dZLO1`<Y?'
    '6x78V`oEso-!Vd}2x-W+lRs%$VC>WIP+}>2LSeQ2_Z9|1znOb_bzOE?)}M$s+xNAk}A_^w$VP^0+xclH2c8(1CNc1Cofl0-Y'
    '~QRr)kEJ^?xw2q#y$a+mY3zj1^yi@(m<c1pPsr_knWTlFC%Yk@#qq~ic2O`LD93Qo)3!=09dpzXO0#>_V|p_Nhzdk&U#XM@{'
    'nI>4MG$M9MX$R_hp7rS0;Sv4{DpPpb4lWYRO?$L5?i31lEpy;RErm?u!GXLmup%Rh(DL;ADwie&m_mniVPM6J5{lDec@*!-5'
    '#tI!s7#P$F#Y58#1Cv8>cpye)h2Atp25oVe7?|fY6K{*<Ays;d?K-Cfa;m2bH#6lL=l_JJCqs9QVe)i)g71&`=W0rBoTq(l{'
    'f?X9Y2KM+ow-c8Xb1+rLA(Er_Za1Q&74qQB{#F8Uz-45(V13~P+BQzF+d8@4P_VtCtY`5zu8vg0-mS7LkunC9t!$X-O&!{dy'
    '<T>7Kd61Z`lzKXA#PpgcTecMsRlaOTsLzSr^H+)(Wwk@Mocf#ccOTFD<XXd_HHUT(;BiaVQLF$peXx6g;@QTYX$3M|!Gchju'
    'Q6Klm4wpSlQqF27<~;ZAWQ4!OK9!J(>1;6jl)^C&w#*{-o*twM2Q+LoOji({pus1W;7BtHRlKNUuilIRjF(@=E9%ngy_E85a'
    'y2T|!=imwL`omSxUoG**JC){#=wJn~3n8=fqUO%2Nab~N;d4RTf<+(Bp{pdztAL{zKFG1v$gYO~6NiFZ1x|I_9@`3mepL8=n'
    '{gz`GCdbeV<jvKcbVbw?x;CqlG%821=kZL|w0{1bps8l}ac6kZ2WQ#@aDY3ZtLm>d=P8UH%U#w4^U@9#YLu8rt}bKt&w9G`z'
    'NoiQhX>|UMacK_jG@TV`lg!`-^zCVuH|16BtT8XeyvC0Mq}KRJ^V$ynIPBt|0#JT{?wfDH{0P^ewJQ$GMzE=bELVwEL%Dxpe'
    '9XI5NOGa9kgIVoj4}{d{DKNE$81?#WHH&)uj*uCv^ZBp!s*PIKn|mC}2u&jRnvsjE(~SiJijsaXC2}an&m+a2!5@s5R-3XvB'
    '!JwE9%3@A{<I19%~Oct~C*3pbqRu_Tgc)pR<!6!V-=7$BjstU)V5rKd?uTMc(YX}c6Ov~Sj>?SoBr|KcN+gBoS1s{I6Ca|^c'
    'p$#vnt8RkOSVT$g{lIR$(@-P;d?1|T2y$fE??s#VuFbw9Ze((XvNf;fdPiQ(}8fCn2Iw}{_aR?(cpp35==aw@E_E-!w=}a5g'
    'kvTkmwF4#xoUd;0W+S5uC8c8Pk~&DLwEIrQYex%~>q_AOUIBDzqRDmlYpZ6e4HRjucbN@50v!iULV5c^?|%{@A+wfCuMTUO8'
    'SlnM;VBj-?5t`Lw!a0>s!*6)lXxI&RQ4VqS1rthuXU;;V59zGL`E`f6)(oYpLpqBiflgT+m<Dadoixs1WUwICkv1UEa<(;k%'
    'SueJe*r%b=M7FX&!^}QtN5D-nb39D`-jAJV0yjCBEc!oUECLvjM{QU{Y}Po7v0)u^BeT+7lj)PDLS>(GFOTvl^MWd)#U6g7z'
    'i2NoC_)w`75K!WUgFqFsJ#1b7}GmxCw<Q6!rk<pT~;nv4Rw2gzWv{J#+h?$Txo<7W2IW5S&6!l6D8TM7&0vrvpLqj5$;6A&*'
    '2d7v{rfEetlDmo#lOxtZy5Bzh!4++edfWeWR;j30!<EW<8bEi)MldLZqPq7hK9dADm0xG?BjQ;FHUs+Zen9_kvqgsQqzwmtU'
    'n75fdY<?JAD-rE=&`K#ImXMf~zToimd8y9xS0C!*F8ut5a#Skux6fo{H~)*5lH3O9)@>pOi#WwHo;B!-K^AQ@n1q@%NAc_u('
    'NT>t$#M;=n$(Ar?<uw(WHF9B6}16|nPMnRaZv=c?G>%?DiIFl&UJi1SDSEiQNvCR*A7chi>ULRKQxAWs}&eV$}6=+GXKMHQ<'
    '&lBzjR3H8GzcbUnyDs3CJun>-;5Eij<`_nAF`*ha!imx4knPD<dIt;GuOiC%FL+4Z-uUkRyGS^z*E&&djAf|1)GB7OwrNy&1'
    '@@L~q)lA7?`S)uD>3&_>}q+#~0dvkF-IsrH~BH;IMMR0|QIydpCPYSSty_D%_V6PH1n7lm!5))q_b`X6m<t?|}#jj`T2I07='
    '2)L(3zy7xoGy4C_|QK+<$!HJGEBtv+E$DsMT^q2wFVM~AmIyT%3c~XG`X;lyKcmZTEcd#xx&jWFQi@~#*f|J;$op9Jc@jnZP'
    'Z3G<9uJxL(t~5{!dcW0>`PM5znI{i7J@HAM@h+-gLHsCCsnG}Zvq!R{5yTymfl6AJ(zh_@cql*aobAUb$C*aRHqYT=8u#8tb'
    'X^XLF|Mfi_%&s?SXKxsn0zA6440DTBWdNyS{f!C8UV|yBo65`zQpmex7#F_d!i;?RjV-iWapn&k-qo8dFDO549@%&Re?Va8I'
    'r5h818xD768=uBo|w8W|y}3prB~ufOVkTBhLAfHzxIk?Ee&gFGmlBkNbqOoF+MP^6CMD<R4WX9)df57ire)<NiNCmy4B~FLz'
    'D2Z2k~}({+ZWCf3ocRWS~7ipju@B5=S!y51XvhN+BbsVoUMdRmIvq#yK*_%I>GCdsciFCmNEPrpGXgz8bHKvNm*5_iql0xwR'
    'hi$uMM^Fi1*lK@U~6S1gWdWpI{wXOyGWui%-;l|uCNK1jfEX8e5ys3}Is!e)S#DhzuB4ey{X&>=M9<;jQv(iaOJ`hR~W9=Iz'
    'y}pU~{&G74V7;Gka2Cu|93C-GtES){6h3(gY-UIf@Y{rtP@qP(^+8S#G$n>|F?`||aMcsQbNR^nz9Ld+u#EWO70uR^o4R6C_'
    'Au@p#_<cm``b6NvtgRky&<0}%b>EOqXW!>x?td~8#0Gs)ws%Xx2f3H$)}9s{^vp}qg=-J5d2E<UraJ2LQk@efWnWbe0oPCUI'
    '1d1OJO)T;X0krDWEi-uT!?>wN{g?O|-jUMQ!=?of%%gV?4!U8V2nXFZ2pG=<Llt+~JM%0lIzW3p_Z}LN2kw3egD@p0!#C*hb'
    '=8L^F-nH)6y+%Xh5e?K!F;bZK|Axcu@js!c6~Jj_UJe6pDHca5`L3lo00i1o>$??2#CF01F3Oc&}%6HniN(1Q7h-=-XhyYo0'
    'Ph0x6*NzeM{lc=ZTk#JJ$Ot+QrU;YF*V=hhf6)YFN#rKsByDvbl5SgfNcgW7sUvS^I{O={tAP?fXfnSr~5g6CZ5O)w!_mM9D'
    'LgG4oY5KpwL;p-tPLn~YK`i*@HSpLz9Ygj@=V2BDX?9D1cdGG_t)fC8Y9u&vf#!bh1(ZL4h2Wmi2z-sf=Vw{*B_-$0Sf~bj!'
    'wfo}Z%x1|{PX+-fO%$1x7c|g-{Ja!$HROj>o}MA@u(yJG)wOpCY11F$yrJZj7L=NC&O+XTE2_$#P&Gmn8PIpIVihjqbu4!2#'
    'i>#2l0^$1PP-wG`e=tuOCJ5maMe7!FmLVZqJGs<QkTq-ghEpu|3}8B6hmMQf@O<BE;Ax>~vvKhdCFx#~m7`ysu4E(E-*Oa@0'
    'lp@*2B8`-+Eg9rH*>0S2XRt5Pkyvgp>JA}lqaaPcb8fWV`b*|?P^=t@(HXWMZJ<riWCC1PwevOWzD?Xn8VD>@Bo>fb+0LMM0'
    '6o%i`Q3G0X<wwx3WU-*(+KTJhVkwr`x*c~VG5A55N*)@&}*1@M$*z*?zf9PBE(b@Lu<#NefW{iv8rX20L|K?T!SD?k{n%`|H'
    'U>37qnTu%Z`qG%q?IP+*LPm@#MK-$>7_smoMr=<gfKcz>`-I*V`j`O083BNtt-9MCSp0>^>GGib)w9SJy$Oc+zyqR$TmN>{r'
    'i-J%7$`3Wf@M=>rS`_q!;0FLkbw%NsuSUvJ@oi$p4P+@>*P1lhZYA<sGXkxiF5ENW~4Z<;tm#6%_orWD5#hGE5rPElu|^L1r'
    '@*eZ8p+RNsjf+>t>r%Vr4X-2GL(l5<2sr3YKXoXi3wToA}Hp;Ek;k5ja|d^*hLQkM2CjOpTf<iNe5tFt_vuHz-QdXR{Ac_gL'
    '>XCablXn~MnLv7&~gP#AdL&O&!3<!nMV(xm`X{QC!ys7Q2=NrHe2Z6v}<$<Bu3x))=@SedJ3ewsJs&UD8(JXqWC%&F;H{KKf'
    'S8jre8Wt)lT)kUm$#~d45P?8?nk+><T%5RLNBpLe;IC3Ld5kl&EFUbdbc`Drstl^E^Q|(;#NX41KE$d;=z+L6naty68i~rX!'
    '24IL#skIxAMnl<-fI<!zv<M#MZov)kA#0Sh>e**A&P~R&J7Fx+_3O&lwRbWK?`aD|!mM=ui+Pyy>gX7~Go)ppe(#d`O!$VSA'
    '(T}CC>Ge(WVk2Ati}2s5C-WE3i~V1xfLPxfW&Ei9|1+}Ic$HAqLEO|-c$U*B$RY_9$914k{`FO=@`&9dJ*+6)LgJDy;d>+Y7'
    '?sLr_C#ZX)^EbKpI#HQJ+RD@V{n_9QKRPQv>#ujbm7q)1Y`){gF!tUUfSMcd$Sg8P==FBbW0uljo}<32ZNb6>5X0i!Ht#{Im'
    '!O(4Vk_JG+ngS<9jDv7pwR-atWCUP!>wBNu+oDdbZXl`O3^P4PA>31;uKljK70f3|O2)yx9=;~HS6ojHlXH!zv-A@P!sr4cS'
    'zmP0XQN|8=7Vz_z2hm}@YnaWl<1HaVmg~ZKxXwEJ7y9Q%$QqBvr^5(*D`lr>QKWd)ggrmXvI8{st%ThPnvlB}0q_lDi)<U>4'
    '%^ty`J0-)F79=LoPR2rrUKey{eYFMeNuI+M4iX@F2-dwuMPPoFs$%Ij&80hfGR`CTFAq2gK<(#0#3;8bQFO5@gGTR2Syg3~v'
    'kb89uhSOnG}f!*N3}}it*EZ1{U^83Q#j*|Dm;pQILNgJX%IlduNpWm!vFK|CmVk=&s@}ibw>h?YkioEBedn&NFA_cNTP_}{u'
    'MPZV$fU%up9}}Gox3w4J$vvQ5wZq(EP+H*iqk^7cz~nH<pVh4Q5g-f^XCZ@y~YE*YKfGaeKU>b95sP`o<Tf5BM^Gk<{&NWd+'
    'nsajtrRPY$%Mvb7z$uyX)s4+3eCR@ckqqF<pD@;mlKqMh)ZIN%>mrw1j?b@-fuq)%M4LDhHZ`8c|Z@S*}puX@A;tLkch^Uf|'
    ')<yi=nQ9|=tl5e5hicc~{KnrYf+~gBkkUgu|7tjC8Ph@t17QgE$tKlBrJ&#UT3Qwukfe<9znOZh&OYyoxN42(S1~FMW8!b%S'
    '=y1)7wl@j5=f-v(inQ_JA80L2MVTU7_)r@npKto~*uJ4CDmkp8-Sw7Szg2UasV1|NOVfAsBl65u=Q{B(c-P_P{RLG4Gw9cJ*'
    '`k2%hnW`AB%zp{hd0zY%M1~wSaB{cf#H`JiwMa`8d3oC3>1Wl=0IX(65YYrF90wYT06QOp>2>vU6-BP!guCdvr!;%gjP9v{q'
    '(fG8(vi?ltb^-v;9jU%kFee3Nv!}ZV3=^Giqu8EWmO-Jlg%n8z0dt-_5xH27Q@;c+)fBzsI0VQeyI)TiVuM)Xsj&Orjzw(x@'
    'Z}dmB5MNN0WB>p^<Yt(L6n90Z)Kp-Xnr3g@OYGbhLTh+Es=0;)PS(b-_$jkkJetI`q~TaAqhO@eSv#uqAl!0>e349lw;e)*a'
    'Qp|j<L{k`4f3#-@!vC)+UT@?ibD9)8evUEgUB%MQl`S|0DAou2nT77(ApB)7B<s6tlA8rG4CK&=m?e7yh)JL3%@A}JWAYy2U'
    'pbLb8S|{dB0j9W$))0&9u7hJnLtpl&>39HAGu8i}<B3H!M>HNIPy~6LwM5a@8|h3Lfb}k`Tj-JZW&6U56l{y?;Nz8vFIYdxE'
    '-Zm-`I$q~0>|i?6b&cy0xEK8z%i;!PGmxNPV<^d16^ZX*T*v!C5c;NLy)XTRk1!Oy^h4gf&>F5ji3(V*_>sUZ(X@|&=Z#0ct'
    '}bBVwFw6E9$1R4UURlZy!r;$L*sUnI*is(#Uc*CwrB0BN+4|l9=Xhpd0m|02ug18-nLuKrFiURwAvFZ4X-q3f;Jo;ew=O`!|'
    '}06+A{^Rme8(fR(tB2<|C=6|eJu^3_1A>ovW6Oub2f-)BM~Uc&gCpR;<fZX!;c1hG#?^nMMPT{w&1o0BHlozhoyHsVB*$bk1'
    'HCsKE`%d4<It=SO^ME#5r<5)KBS6=tK@@v(pSWoMQ+&`cp^0qtzjp=E2qmKK-g;e@Y6tsu(;n~kI=EU!b?@(=<%my88Yfned'
    'Cm@i<0kt!CR=9L)d27Mq_{u4yYv=2Z68Zn-^#ON=1Vr)t_|}^Xr^j^tlHOOsY#JHg#?DGT8Qfq~8S^-XTX-)C(xVu9$`*y7='
    '<r3ci8F*GWixwy3noYPaq~g_b(f#=ElU?WW#^ap?6XKJM|8`FoLtWEHC+;Jix9I{+DnL4f02G$7VJnmkaK~%tW=jCxSe^{jZ'
    'V3IQVZhCHn?e*X6T@)Q8Sk$gk{6@?^;Tb5B`Px;{NB@u=c-B=z|-??TPcvo@L<oun&y40*M>9N&628$L{y%N~D*~+W>N>2Cq'
    'Zx6TF&OoYk0{*rG*bkTSXGYXnAErAS$rC#IMEu~VNeNQK7dXLKS|Im#JT!xi!%oZOwl?RIJqf+DM<8OrAW5!HXs=inbATa2o'
    '8cZglby7OrdI>doPJ)0HLRhoSy<KSmIDjv>F%U{bgnGt#RdBRt8KUFqyDN`!!-EiXcvO$^o6iB<L&XoeR$)Lb}ta!$WG<?_D'
    'T{1qfS7AqfR?DK<tziuMJotu?hh9_f8d_&3`XgeKOwnCLMAa_}<YbYmFuK5uDOtQraOrD_&_{iB@rWE|s{v^=q+S#Qu;!u0j'
    'm@*+NIaRnS`QRf-G<uvz(_*FKtG!QML*XhNlp_lEr9!2MwKjXn?DLho3=nHLH`&?wcf$MTYz$60K|(x23w|xT~53w#gCUVfy'
    '~fbhB>#I-L5$DFrk4txtTAP>>aw=Y-+<noIU-cqZ;Gr;Xaq;fs|IIK(p7KfnJ0U8DBGj+1|ud8}r99tbOgXLm~=viKfvamfn'
    'l>gBBiGmcbM<(#L_9b?9);HcroA=pHsKz?1z_Lk1;5I<-&^DcWNMMDL|8LUa{}ci8Gz7yydljYlo@F+R=soq#$T>s_svvN`Q'
    'N8XYT9jOGc09ia=O|J<HEd_O-XyhF=Dh#A6TJ}j%Z2aht_Y>F~0k9kq7$!MkTI<doG*uQkKXH7T%#SZV(RoT^=8rCtdvRf{G'
    'I)(Qt96HE^eMzWgPqbm2eAW71dri_bFbgRfz_gX3GWu?^Ut>~KUrOk-6q6x2E2pcL^b<>b@W3JN)8Wi_(Cr<_B3a-qknu%>1'
    'V1jHDh)TqjJW*tqaf&KCcu^fH43huK1p^ZMxiDu#cuVm!z!N7yE#qsc#B&Y)W7F2%|8hx`qT$E#V+(z?`0VD5tSk7;NU&AZO'
    'o|}UUN4{!$1G5tUwC_y1vFM6!$qB7|>}EILLkvWy|NutmS3SoIcp1Ces)SEan!U+oTSv7NZJ}>{kqEI*VGC)}|1b_F|q2@c0'
    '9)6q(se2v^x_BBM!d1`XZWKZrFhN3zj(${ad=LeK#Qh#x+Ms@lHOKWfICs;NJjwAW?D$+ZsG@xp&64))o&&_*nBmwgHvM2&2'
    'sAMNKtW96SEo7b$JO4ajqPLW_avk}G~By<^hHY1KVhARq-Dw|*dEs5t`{xVr8Ea~L**`_dtRke~a=ghfK8U8^kXR1Fmb_1<@'
    'H|VAy+r{b}emSq#&p>M2uv9aLH3xDU|NUL(b*#rsL%j0--qQ!5iqGqf!Kf~~0kt-Sm_n6>JS4aG{Xls%(`f3hYoV%1*)&zm>'
    'aCeiiIc2*-Am@L(!}!=>o8dg$A5gfTEu@Pkn8Q|m7}O<yWT|15%}z0{72W}(`r|Qdx?sKX*(Pn$8mfw6Y5Xo<#4RfsyD|-CD'
    '!MrwTEzjraejb$jSMwq$qdjF1SE@-M>kufiDC3IEcng=Hey(mk2RntRoHWHl<n+`5o+PU?~CFLFC7CRv_kNrQU}vPKxnpcR9'
    'Jhzjayym|L3Z_XJEverEjvd^aYQE#Fa|@h6h!vr{-VKuuzJ51K6?;z!_C0Y`e<$gyV+J!+nz{o_zN3il<sQ;+E)buCKP*24y'
    'qt>oM7leu}iByj5r$3o)pZgVR>p2^>J3pbl+4}NIhLG<drUzpraB1eaRe<z(q^>T#-i+m3&+oI>f9%08LnqwC6IZ7{$=`N#?'
    '@W+mu9(ZaDv5VyOASW3fw&R3mTEf-F%0PgxheQlbG%saWE^j&V4Po^E&#u?x4YQFS9-C(5K`U#jHdPyGx7>`xwL#FX!uz^b@'
    'blv6CgiqYyO$Z=TG8TTCat;xDYs?Oy+vLD$&O6=CaE7#nETIT)(WUVml(W?XD7VYYr1}@X4t)?KC~c9#}@8S0G%k5hHEqJoq'
    'U9|f`Qo7yL%y8-jW7xQi&szPW(G1YIm>~O=FR?v8T$`OO|KDy>uxFMbTLV)Awqi%d8qbGj{fqHiNQ=1KRc1%W&w1y%uNKb`@'
    'Z5#v~vPu-VCO+nVXIK0U}!4l~^`K2fk_GqIXU$0EcJ&Gn)Z70;%V>xoak7{u!gPb1(hg#3~r6z-!>ZK7JwzZu92q$7mvok^-'
    'mpoy3j2!tnAtk55|<$K|N)`Jx2Mcj|SZ^7se<D<Zngy~#&7I$g(_|CwNMV(6i^e3+RCA9d{03xHEFVdN7-q7;9&`q-k9r0J#'
    '5gzzj`~;S`d~T2=Rx2t63sX<;s3W!`pF<MTGpl~=vSL)qXoi_t#H;>6V(?d0#oy?YW)4bte<H4|U^mVVN6wNgN*<&-bHOz!q'
    '~)^Kb0Z!`fSaWMD?ntl?Yu~vu=P;PZYf2~RF>Rw-&4ts1bU?3f)~o=R7utgwk*5Lvw!}0-Stm5D0yaXLEaEN0Z9F!$g$kaj5'
    'lmQbjYz}=8YW}RIecKZi0GORQM7IJ7DE5(J%EEBk_h!WVSKxP5QHitK@Z5m@Ukou<(82quUAw(97}>R7L|PZhNKB`+3||1J>'
    'H~E6Q?8WhKsE{2>MQGwNYpsZ3cmfu|`KX|pTZAu3YCYmjF2{K$Hwo^r@WGjvG#fqiO#6?;vhu#kmv0S>_^O8*^2o5uXw<@zz'
    '3if-0wa6TZP7hI7iVHp%&EE$F)ihDj<g;bc6z1YQh&1V({;=42rN|2+#SUle05)2qCx@Ga`^+TR05TB8!u1*SV+3y|2L(8Cf'
    'LrIIk>s#f1OW%jY|FE!S5~4jvls?(l1R*{YHi$m+qum0yBZl37?{<4N?pPxkL+0ntd<=|Xb2hK+Z@a{AxnxmUfy!DCcN0iM;'
    'flBX(wuLG7C+7R4hW<7IwbxtZf4GS##?$WdersYg54D}$2cQ9GYI^?%BHLbR;(Ha^-jv%<qkNXWBrzSLUK#t_iVZioDDsen3'
    '6mtE-O9`w%%_r0;M|&sBbBWDiNbett}+|xse!z8Y!JBL$AZ?IG(M?dL=_4GnTl&J&XunDl|PCTORyI+xGJQxD`pe;bJh+=Y|'
    'T3h`xMn#|k2QTZ~;7hPHpC&|qPXK%4>5nioD}Cd&c9kb3tk$6e3%L<I?eoZS}zQ-~Y>3MXy-I2YGJwSy5YL*EYL6Yu6`si1y'
    'yn9FnyKySP}sjt;b){)ra1b7X~K_z&NiCH$^E&~s;wIK)SIa*%g469#h!j2E6Ft_*4bk*jEGItuLDk_9AkO2aB&x-q8aIwto'
    '3b2NtZat66BQgnd=*ua$lNqDWb$~6vet#hs9O`70oEoq4@4D_*@TtK^ZrPSRT7pP!P@*cvS$Ctafnw6nn=e;t`)s-A!7lwK$'
    '#P=clKp`(NC-!Elx*H_p^3A08K@@{vuigg69W4D%XD2-{RD!1oM-&J>k_&_*drQb0(2FK*?{o3r|fC5!je-E4y)yVnWCAdc4'
    '{}1qd@A|zdtPI#V7n!*^LqgH3hno;c*ut6o;>MV4+K78M7MCt0Kw@_Z^(j7$ISnw?Sy?0)MsJXwskx<ahLEIeE`tw;sT<{Bf'
    'M{82e53L@oK@2`bv8H=r7S5^#<=J|J9Xw4pTds9MOv7*W~Y<(WKDFTt5xs}f#O9Y12)!)zIr*!3SFHsLQ|r8x;Dji=!;Zb-`'
    'X@1;6;oL7Th^;lbSXMt(egWb(4;IO8-j3N~>aD|1PC_4*@G17Pw)2bpVe-|78Bl&M&Ze-0?=gJZ|!e*ch`eu&&;>S-J$>t>@'
    '(TV;VMT3ZpkD{j|KVi|z5<`q1xpM50qebVhj(TaqzU#ht#U=Rgfv=~o?BfiQfD3Wb2w|??(1d#WR)aBT=(yi82?z>4V;s{ol'
    'rKXA_OF~0ev<Epy9gT7T9TSE<Jy_{FKI2lYNuU7E^KFg^S#JeeXi3$1*m@Flyu1=2y0x#0kco!4R$GBur+zypQ^2}0x6Kk#m'
    'xO+AOnd$V<ZS}MwA+8+tSxLWchF>WjNp%V`4^74sv<nDcpkO|JHO!aI!|?r=xq;<PTn_#ZM%%HWY6Si$k16T6sQFvE~>LpnY'
    'c+8NZazeBHLM#R-E-xv{WMBXGc3Qzf~3er9qSN7oQVoQ2q-Ry$yiuSGMQJz?WGn=Y8b_@c1$g?zm%0^KiSi6gL+txi35xBJZ'
    'CJs>9vIT4nSFmQYFe)h(f;bEEPRQhGA9DL7wELAm>qKY{cW33kA##_MUi+~`63-AcXmU?vRWju>W*$WG;?|<D~4iRntxmz&p'
    'c+|!)ya-T)as4%iPnrjL5|7MyPM-5NGbGh$Vx2X8s(C@+7*NtjAS7-ZA3<)VfT47Kc$W7^I|mo;cAhp{a_Vq(hH$7+d_)W4)'
    'ZZhCyGbje9Gwg0R9|g`4Rtl6l)syUbAdR}TVbun6!xkVtU6vsCEn;nvU@=!7HWxGo1i3I{GzLOq}TVFTE_ij9Y+*&ZbuI^Qu'
    'XZ@#1~B^1F-Rq#u#2St-|3FMZ*@{Z}CjqP<{G{OMsc|lmRthhnawUQ^bc5U>3jWAt{JGNngNf93u}uNt|m|(?sC7{RY7}52*'
    'I^sH}eGUU(d2qh{^K7vgv_W)-JZM%}_MrtJfG@S%(gv;dR<VjA27SyNr=Bc6Q|uR|s$s2gPfDc@7fzd10pA>ZgM=?{4O_4D{'
    'm;8P4+Tq&v7rUlQHYNBi2dZ6up0;{PPn{Epv+uTgVx{I&G!*t~oSuro25*53X(Bx29b-|TC0M+~+%I}AFPPXjwX1Ds?jpNnt'
    'eXlW4wk;pHl$r7&I~S3g0Y@|dO|skJl@c8Y6W{&1<vJb;&q<2msOOK}P#XudIBIckVn2NHfJAltJM>%hEF#WSQREEesy8Dte'
    '#5jd8kWre>(As@&sqJ~g&^Vh9eyKU=W)M7KWLHBW*Y1aDQ2U)jJM*)LdpB%j^gCkN(%`VHRp4q;n8V)u<wwz%zx+3A4ud&P}'
    'fLf4VtJJJs9~0<{H4<fn*S}Z-~}Jz!~zx!yr!@U)4#w8D@^_KayJp{SpY<uE!CHag>`e)URg*c|!H+Gw1{+DH7+jATS!P+=^'
    '%Wi^gihVo#Gx#aN(B4$|yXbVP9umEZu;`<Z$KyCd<>uuNpH9!DeSPxL!%0d32w<Y<w&Qq^i@{Li7lH$T%>COgo7_fKX07wf6'
    'gc4X!mB9l6f$Q|7ZDRbRP9Es|gdRE`_9Q~fbLz{r<SKbj6tyvn0wehr`g)|1a#5u6gK!W_z?lCXfPBoJ&t{xf@9LH}^4!>l^'
    'TWFtfzr%e9Qc?+@|KykDKdj7T?Z~%)%u9Os4Gsjfz;(u*#8+JvQTS-6naj)w*AI}x3~`!bvF#Ljdr0dUy7jHiNjW}V*t6Bdb'
    '^(sgPk0#OxDjsa!-V(kc;==M9g#WXqwP^Vew4UjuZ^s?7&nhJ*m4<aH~zp=t!c;#-HgvkGUs^I`^_cB&!va~=X-FvC3x?(Rz'
    'Inv+c)e<0hwch>Le60AjhX;rhkmG6!sGWwmO$crmGU5v{91T0R(G*m?C^7Rs3F!1tCf$v|*$vQ}T~c9NF}+pv!5FBI}_!8DY'
    'l=5nSS&@8F{~f2?g;$T6ZLi>^ugGX@g0Ipk0^T@>xIpNtGT)<#ZaJ`iThuLcKomehJ-Yzky-alky9spi9E0@PnW8%8iFDE1v'
    'T50?#x3s&FZA2GJ##8l&7DQI>_JLg%LI@Nu6{Z#3SPp)>Gch;Rv1z-JoL>D_{p>LU`0wn#=AxA>Qm2TfFqjbAyS;&FJ4T%vm'
    'Aloa+O$=X)GG(r7C-+MOT}gcAkz8qF>;SVpc8WBt2KQZ<9YE_iE;S-aJWvTr{V_l&{wEa&jOTs|^33xpEa_!DGr*s>_tENZT'
    'LROI^Up3T6e1~$l@vhK(ve?Qr+JdEJKMzJ-jQA8dBu{2U6yl$t;r)T|Gv5lr46+D{rQ-2(g3jAf;c9Z0gFd*VCoBj(>fEHW='
    'isOzP+@Qpzsk=ii*+<!jn<phUg<`5h0Y14cZ&3Q+Gdh%p;p(0!Uu02upw`fhv}G?MTa89yG&qfR05Opllx)H@(967Edv14>g'
    '3{215N-6G1B+U{VxNX3CmcmaO5~zi3A+)48i;QoV3e8yx`I|2hG+`9pr8?1Os%4r?AaB1foCD<*)F)%D<<EwBf$6a@Na<L(&'
    'ZI6vNU1x*G1YM~M&5p}7OqxI9_QwAy7$eRF~GBe9|lRTZ9{qMGimt?ny;o3<aTqd_51mKHAfNBU80olLuS<+8%Mx%@u&_5Ny'
    'K)l*U!cYIwgDqNLegxT-_0NTBoh*RhWZ)aclUPx4eBxF$OE0taDZ9OANbz^&xG@X-I!Cd~_Swa(Il0!=eIVQsFwr=6Vr_8BI'
    'Y|Y;<?KcY#-VXA19a$|P5(qY%j#pgp;^FOsgQ<TA}9Q}_PJLe_REAXmK<$lH>MXXOPwvBG|Mu*Os?J#!GvYs-JE>U!I4G8$j'
    '>c7gx%AvkT_fMNxM1O_B-V14Q;D2#qKhDP+Dbfq8K2gr;q=I!0vaKBZ^dFDpL$=&rYgJIjvHLJ1HwCXg1U6z;nIS&9P~C{TQ'
    'YXe7p9>%`d3g4^un?7wEHX<y3P<D7+uy=U%lOhjwQfi~nto>&U6gbWJv;O;l=G+1MGROE2D@RakE~rG;|%^`i)12f)RLC<c5'
    'F0l`W*^W-M*4ks?LJQVNF!C-{<_s2fRd59F9&31CU#Ux74@gWi&%@9ujwU|93j~_{(@`s@2l+JadjPyWE)OBr`{RgX*OU@r0'
    '8aTBQ9lZ4KhXil}MYF2wTmp{Dr03E|><JaK$=EjX5y8ds3W;2T2fXQR_Ye-CN8%1p0nO<$gLlNDX^sjsf<GqhhK-ot4Il}S='
    'k|LIO5U;}wr;^kZ{kFhuYl%+o6pms9MDH@^AXOKhlJT8hC^10B?M#%IU-wk@NQbRFj!rCoHz(QiihAebZRGd2JjNj#u?(3O%'
    'a#b_vduo$1O$v7evA@$+or@Qv{i02{J$(uGsXKg!xdrxKFgc_Wavl86XN7rrZUa_3h(&i3B<x+lg)7RsR>MOeD3m0gXy|TIm'
    'r<N4<QWSKNVOWU7)Cv;5FSjvac5_FE@I2<+lgG!}hq!AkFAxfx(xLQupvce>VTs*UK??!FV^x|YIt@F>(fT1qaF5Xain$fE{'
    'P*_Tr|f2+V;b$yONh=V)8@Li@h^E`b(s=Gzqn8TFhPhwBup!D<Xhzs}8-=;V~n{Xzw=RglhQYH)G{|lHWq~8!djz;ZB4mU%I'
    'i*By%>_tccbnJ;2GvQcdU=(hmt4@vMnXuxbj}RXp07&u=d`Pd`>dEvNGKwL;b37S{t|$K0$>)1R{M(@Yhk!PRnMqCEb=B@@&'
    'o5KYfCm=Ha{N&xQ!~ufK*#DoRxFdYc^vcdUyT8dPE7w%yz$*$Lzy*BUK%SVg_L7pf<qw1IIZ-Z7|LBN!e*C=EqgTx)DXJD?S'
    '>A*nTn(SXjWs$f}oBprgEwr<0!8}o)Yn|P~Fa<{BBOwqxP?)>0Y&qzZHF@n{eUm^$2#il<7#}HfZ~h|C2A(za=WNg*An-<!!'
    '!{%gIIg{`jac*bf!><b5Wzw6FLzWYSEJwv$CaD`SiNSOrQ75#sNf9P0$2`-bZLLZDij*{{ot?{wk2&zD)AO6z5O3=^5^erj_'
    '!n`K2(p18`4H}zZXP;Mj#)<mMn&koqcZ1`ET38&u$Y_%Irm?=te?Z(wKPSgbllK~9up=}7ka{w;Of&^d#axc{R<Ptl#C42>)'
    '1f!B#1=j=IwM9WQ1|)3iTZ|+s@5zc|=w83OPT{MrKD1QvUcFB}Cz!To?YKgh_NX|F!Ud1EKYzAz>ddCo&2!Gtb#T@x9k}AAM'
    'zA%ZWH*`iJMao<Fua5}hT_EC%wIem=%uAU#HDFY)NxTJ3{PiB_-F@dW&c1lal;s%ZQe3BAC#ycL%3OpzaLaY+N?`(t1UV!h6'
    'c7pVTxC|$}^scPnIVET+@86mmQg_b>I^*ju+^uxsY%%Q2r1l()IcFQOgbAGlJ7nX#;+95(Z-@&M1J#b$^I)Iu9p>tT1$ig6{'
    'TIhVf2&?1vHQ@}=T(I&l#A6I>|XF(cOaKbBU;Qe;S(@aky<YgbXvzav$5C3vsA2jwlF68|qnl0q9?Yv!1qTMo-qrgxt!s}~9'
    'NyMcB+)mZD88*P4{d1<kohq26k1o86#Y5{6HEB*+4geKY|s=Z)G#3MeG+^P&Fi=rNoghb+$h^1$O#?#A!v;x0}hu1^Lu*{Ao'
    'dSpeOUcSBq<{WH6S;Kb=H5ykt6L2hU>CFzYXF;qzxs_wKRQ!gu&uoxODWyrca0rJ?^Z1$DpOPtNw6GR01HEb0ocvkx;&w}@l'
    'B7QJ@K$IwkunE={&saS4TF>TfW&l);>!4nNbhZevAge3W;1lV>hV?aHta-_Dct6AA=7uE-{l?J=2<IoJ{j#Ig*5oW?BA)k>O'
    'XrB`GLD04~&O011{+sY1Y){*GmbdQ*Uk|kyU~1wyD?xc+SeT%y_`jD%I`8*p|QJ91i)Rg#Y_ec{vo?73AL;YRf+I=dpb#@zt'
    'xO%QyMn8XNx(yB=1IsPC@|<T+>XrTHIFFi(W%pOi!|t+nF~Fu)&wHF7Y)VMM{X7mv*mWWglNpzN7lJqx}%h+!ESYPq;nDZ*}'
    'az>8+~Xc2fuiPG{=+aYz%$zwPo9G@~Sfzg;*4z<mVS`UUD1zBPqb(S6>3WJ&&{sM~g26Fc}GxRo^Yli*<=BU3$_*SFf0~P`I'
    '6ImpGS)_g$O`jzU$!DP8w&?RCY0i)*7RZmt@Eu^*t&BMz|5^l#(BvOX7!+crS*P2NjCQsr$U*61$br+rMnbX`1*CW@7mq<~^'
    'G>o-)}v)P?(Jy}(!8p8?*O;|L)9LDD^aCdDa<YR3R}8H@r!g2YnwJS*~(KOVP$wW8aKckh#OfrGH)eV{1r6wUfuSqDscXxMX'
    '8rFArKq~j3HBLHBW<>eO=?)VVwPwS}{_ES<OTyP@kwwARbJIRDNhJ^>C0)u5lwuo1f^ox|XgOAku6nGhtM7GbhuWl(n@;ZE!'
    '`N*hbD!uYb&%1-0Rck}9Lq4Wm5)CC(GgA%+mPnw2^t2$;~!Mh|381i$Jeb3-l-q^|LkR<BpMw8gOmkN$K|FeThsfmUzoHQTW'
    'GN!oJ%zU6(+-BRt?Xdx?L-TiaU|GV1T4IH+_5WZsM<;R~iDH(09x;5J>dGhCs^`>@KTLwYRDcEY=mj;Qe*(o;_NYZrReVJjv'
    'XBm{a8q~r?S331?%&UH>Ov)|M7O+kGE6ge5(Kp63RxQkg3UMn9HpP60+X~s4Y3zt$(&uQfjsyS8P!L|oDXyLJ`iGR=|8&`u{'
    'wpHhfViB2p_d;*Q4MQ~^^#~v&ZQbjr(2SpTL^j0i6;{=W|f1cY)+icJm`6EqEv!cXWjOvu4eRU%(`Ps!4%S&3z8}rzwHr=;V'
    'vK5DCsdP>pq?b=TstSJXBisFL%X?IW3oAt|cxNJ)V5zcHDOLY9m!VH{m^U(!a%Jvyb>@|8LbG8)?MSE4HOrQI)25r!#{}d5A'
    'f;b_FaD=$q%^sAg8t4qAz5|3?-ntd%uCiS_p2n-&B|#KsrUyh|XXd9*D=MG>`a{uilO<j$-<LFAK)1@Fqymci{5e;DkBfLp|'
    '1R~(ie6HMvSl9AHY4VsxJ{FKI=HEI<R&LBOd$?}-W@-J~<0Z^Wy&O^=W$XQ8q)_;l|!|m=ww%<U1cEmJ85HN2?DgZe01nkv;'
    'sD88Pt#cS^oc~SRu{%xZefhIN-+8_(J=!(x&WIw3HcIq;uBi={mK^=2wXdIC!aHoWFg~s^S4%&<9PICywLlc3)?Ku)@H)rpJ'
    'Na`f;{2Vh1l=|0lZnaPzG;(HL@B?!t5GPt{;l)%QbNua5xF`faZm{wc(nBbo}VxA7A4x{PEIhNsm%!0O|W=^?9$P#r^mN_6$'
    'Nn9gfc3ku<_C{5<n1yb_JIvSPwyFNNZYkR6qlbC}SYUe9;c(9d#h6kbrnSZBaykTX{m|0~jo+r1un5%F|{6z^Ij9(VHeF350'
    'FBJpL26OquPm4$=7yr%O&ohkHh(UF*n5!J^5U;&ycNY?~p3qrl@kE{V!PJZ*aI8j@A-UQI4UTgu@VNy_N=+@y{zs&+ZGMszB'
    '<PujeRY2x2Pc42~BIL1kl?2^c+*7DESJ2~Ny#+|5WYvj08VHk_w@Ah4r$cUz~`D|?v$cz`6>G-SI(Fo2rjk@%z+`dzycl+#f'
    'KE<wdAnNu<E@kk}bk8yg_9M$Wm{RMFz$9wrLFCE!lDp3%?<<P?Bi?71!-2wDWz?}HubVCwo$gnnXYll@JU^)x`<B_EFcS}$U'
    'Xp;>CryFVP-bjAfjL!}cA^YBaFV$X5}88bCw)7=dg)_>t13UkacsxbSwsOk9Y(=B1=r2d!E_?|tJ6ec*0<VX65Xg@D#v1D`e'
    '}d&BC7Ww2{&dTO7ykEuD3V35JH=LsM_!U((91twEW@$eMV({nk#mJs>hsJBzqQvrY1{dR9B}*Drt)^La0uRMPbiQ?#Y1mkLI'
    'afuW@yNwg?jE-lRjl$|lZhkn?5YJ)=7e2?OsyNDxODj{=I5W#^Ojzunz|<Zm*VWY&E6m&`GAiVugEnzqi0du2Uhq6%np4#&w'
    '2mU7**O_NY;C~FsUC?lRK4aTR(@A$HYdBKhH&l9_Gy?Y}gIDGEo)i^ou^59wj)#Nwx+5F9-LfAufUEW6jN|`RTUq-XG@R0GX'
    '%y+?iC+D`?g%`sY8F9{GjKvRA=8+%xH@95;I0o<9qgZid{RA4uUq)tx#Nwc;hxEXnDHafNcP_2qlJzzG{38GPaeYa!_LVUlr'
    '~KxXW(2)$Xghp2>^h>E12H62$C&pUDs&w*=v~UUf!>1GHke4*BdH7;QHBcxXF7mpZPNoGIUbG3f3+t4C*|AHcnKj$Co^hURh'
    'F!t|9lhB*ac}q@3`a~?fTQq{@N8wEhOxu7uau?pXSk(8IeqZ3-DnUU09BT5S9EMrtZrxWD)m*8Y(ZF5Khs`E1j+1LDRdVhZb'
    'CT0tJ3Y!aX3JKxm%$1aF-!^BBWBAY+uRz^akkl|9@=79V>4s2BI#vj|k6O!+F68}hLnECF5EV3yh}f&Sya?Kah`>`eogXAL?'
    '%i3?ZMZ3=S0R_?Gb6ON|vo|r4F;a{)nlvq;qXiq)PhAF=Wu6NT~{`10$lq>8LI(Hm+v4F#h&4>BkHTo7rU>7$Fx<JGU6U6G4'
    'wpNHTs3%E~($x0z`SE;T71z4imW(L>uJ@ZBtg$D&=+%J5tc3VT<Wj6(Lv=y8a`8`4EjM|m?%Z)Xu}c;_{H{UF_9R|I3@?L~^'
    'tXq5=9s;@mT>RG^|4`QvGY#$_;(svqCk~YXz<=TYH&M9KSL|>iS%jAv?XL-MMHU|?JHJkF?huSL!W4&g_lYrv=IcAdDRp|zZ'
    'H&PwX&CLI|jUU*^>5-G4=qWJS}Ep#(T1IoY3F@2;*j+3c0bL-@G?{SnzdZ!zcT!pjmxcf6M<=tETfw63waPB;=SbcsI++O@Y'
    '&9q|v0<(Q)2rqYcYUr36tJ)OT!=iLTv^nE^cN3dKX1cAh$b=5+I>UWjYN@I9NQ(kX(3!14XqZY3$2!FcJLuIl3W^ZZ>1>Gfe'
    '<Ov<W|_{PPj(}?=I(Xeg{oMcmR5O5t{FSsTqQOg1UY9-wOXmG?P&TZ|rkMQxI$kCCWkt#f^3rfO<c$=eIOZ!i1*k}3|zR3p#'
    'k98m{A_V<S-AnCUg-&Oc+vPwiC8A9h5KhBz&?>nLrA$g=Ca6aK7?%11*{>sn=U+SgX}t2t0?~1tL{m3Uw*}Zps!GjlLTVodj'
    'DS04a<bcJ-?H|^PkfCg(F0FUsl8beIK?_F%SPu|G~<nHq?Bm!MrpoLOZG}BTWJ8vEl>lWh%XZJdu+vvia_k2<3k}|HO?IRWZ'
    '#INVwR9t*mhEEK;rcDSgRUAY`(mo(f;sFJZMy1_FQPac-uUMOR;92irPxmRHA@e09ihpb|1EWxNb}+p0Ldr>-yd#!plbx+5f'
    '&_IuGO`H(E0$@HDB;i(K_#S_5Xv0|H}S?!q<1Ewi}lzVKt`zGExQmIN+9VzGNa0Q|#WW{KI<nv(-6_mLr2Tfqgk>2z?AJ$V%'
    'EBhSYn1Fh)Fg<tHy5AI5V1YnpCg7Xh~1uEsP;^!FG_&Q-OxT!GupJ(>RvU%?Fjbd(axKZi~>in){k)S>lb}n#CYp8+-rKV0~'
    'ab|9)5F#`e+FT7*8b(>LCQB11Y)DId<x4z$+I?dlw~(D8w2paBk_oO(%N3W4J0uaHE&w0p2D7fE^u*hp(GKiFOHFK3%3lpAW'
    'uJJYmJ$gIR59Ta?4)b0<6RgILBpZq3}zV5|GX?@Xi7VuZXq7-<(`*3!iD|LDqSQ&P9wv^G(sk-z}5`TiPEj4iizN#VVi#Ltc'
    '302`DG`~fC@dlhvb#((3fPv?t)asPcvQ&g=j<FWAqf6`q{Ky%?AWCoQ)O0=g%#;BIrq(x2U>Lm~MV8ksS+>E{_u^(Zknn;Ie'
    'lcetiD`I`Uo<Ce+#D)|Hmd5}%~aUGR0Y0>}zhhbg$^tj~+?3)U2QhSbLrX#9GATxJ@DMSVOX`1CZ7%2172bNw8<iEqZ%y2gl'
    'q*l+N`;H9f7iFIjEHJwm7au|4?WUCqQ2F@)ioD~@W1-a%AnAsQ!<JBPx6aJfxvR^DoXj!~*vE&7pW&~<A@l~mz=<a%6UPb4<'
    '=5vwfP;J?X>1E91W)(zR>AA!+<8_Z@lsXtX8_|964$x=I1jammYE=-MHWzy<vD;{!Qr(qu7lW(D8n2u2CR@G?0pwTd#>snWn'
    'kCzj%hANwg;<U)xDf>-+{b2rPU!E~yXWgmZpaL)vbc>@A<yr~n#-dC#kSAoLdFMSX2kK3NM^pwIu02R$gELQq&W!vf4C8a`|'
    '|G!PIGmt<3`Nn3PjXvXrq4e`kV3o@K+WKp_Z5t-=RM9Ti-k$qhtB-6jSk{%4U}-2DF*6J)NY;#XCiCLk&@3`X^wWJXUYk3cA'
    'Us(`1|J{X6t%0f<fVkLzXth2PMYZDq{Yk}#8_a8OkK<oi*Q{~C1YUbQg3Z(f=Yp^hAGuX<tmZPSLzn!fVVOO38?ca^eNZ~MC'
    '7C<XZXz(ea>O9gTnmV?Iq?ZSR_lOtf3?791T94ZuanF*}KYdF+SeEeA5HD5?mYbh-*+C1CHmMWDN1_RSHM?2F)!;}&%dnG5V'
    'CuzBlOnyc{lChW%lqMthClSC-|5%d1#E9P>!0rhs`WTt(XaGWgLCJZ6P)ni^f_m`;ev6jt>2+_FA^Zn9z&jNC;-WAH@xr5vY'
    'wKH5nyyRHcb8cx`3~GTs3B0sg5klX=}3{3yMg<X)C7tbOk8)hLp;jCr-LgP&$$5Hw(ejPWI~~6lzq;f{Y}K!ASh$9&}(CJ-t'
    '<?4XDhTd--95oLVql+s$zddB6x;0J9*f4cF91`8Oar{`L$-3r>GGY_o}(Y)n?Kg|G+9CkeeIeTE&*ut`NOL@q7GM=n%h^fNr'
    'RguvIRha-1c9^@Dw^qZJhbYa?=`lZ^*_GaytJ+LS%v=seLz9Vq??T14RUM2vl6VpH=ir8oUrJZd<}(1aylZsY!p-v)r>>MuM'
    '65@rX_>%-iJ&wGjjrMbD4jBmHVObB?Y<v52$Sug?XGpdEeQ+x`foAmeKh*PK0jx!gr*4V&}V!D|9#C<KPUODpA6JKT0-p1fN'
    '^q#^&tSzbwP<wnVVOore5q^^@s#EjKjgnvp*Jjq#Zh%0YZ&miJe#mOPr%}y906T*bc0RlJ)>0%?#_x%snN9S&QqAtc&;b;84'
    'zf2JeL_siv-Yz!s0zOlY|2kT<gkUhN3tLGYL4lJ(rd}iczO7fmz}5Cp5&b&up>pC|7%DWb&1f*WEe9Yr|rDE6P^LuZ$#=Tjp'
    '#AtUSQvuCJv8Jz8WWQh1E=N0WSCbC@t$Z8#){ISj^pyO&8;-K6wKOn^nM8Re&%~y52oTe8*ZORcC0x-@zNOk)cv|q5$9I#kH'
    'H2vZO-cqHHeB#LAU?9O5x35r5SUS|NFXbn<*QjF#OT#fKVzAEc~Vn>T*m-58UntcYdqDUI_|rQ|8x+N9rvNTIW&B?xs%4hO`'
    '3hIR?5cIw9@ZPG=`ZIyq(QZ9TeR-Ey<0$=UP;f148&0IeEQDF4_Q7Fl1n9z;cM>*9zeEu5o*#giU;>`Q1U8&X{m<|F(ffO#Y'
    ';$;C7wSjV`lysKeInqqtoG1JiXJuh^&r&ppXF8_`g&9SX2~g|ce0_f(zC!bA)_~=k`WP5{THKA3)U4qVE_<r96qIFlE!-|N0'
    'm&B}hW|BH{aa7CRAoN21nuP0V)%6J>XF617@<KC*o9rK^7zwclS^9#T`zB|M~Kr%Rs?~ZY_px6CceG9bd)kxOWBSt-bb`7i;'
    '%gJ3jA0R_1yi}GD01WFunHs@Egw4)goUSp!ZTiEP<ftuGGN%nVr4V6O^_XyTzFD5Z?$nT>j+TPJonzxoEeCL5hy(l6l1a4f&'
    '9)rmqt-2`e*1&<X%67ovUA6s(f_&BSnjA}2deBjV@$+9_GCHvQ7|zx0uz=w+`7ni(!KvOHZH7RMqfhWq9uvcLPtBAplV<Q~Y'
    'UvT95e_4KE^vGO(T14Hm&O+`J>hf1vG=s@NjqMaX`%fiJ}y&}9+2HH9BOU#zy+_8zwq#Sf54pPERpd;J-0zU0E7-GaiFL=-u'
    'V<d9I>E{kSsrqt{^0%nA!=v7`C^hCWH{(}qGN`XNWKV73h$$RC=z#0iRE{R?(9ieCLiu$dPk~A$8Ck0M+%RuR7hruS>9iJd('
    ';Xpu`JXD?-Av|w-RNv&?9H+$ampn!462Sy)_UK?<!K_7o{B|Gx#4}V)USC`3!h`4nb~!kV7OQ?5yI>>#2jO{{g~SImVX8bNj'
    '+(LDzxiu>jvILRmpW&5A7g_TF{JAPs;7>BP`@H0$2gA8fQKb7bXAVPCl@w&ZpxBmj{fpkr?$RY!<`@(N$PDl2aNFB&C;nID_'
    'R(?<v{{IkR{psg`~*tTRk%)WT(E7)j}VrZj`WUJVjH7j`qg14I4xDLF>2aj(ndWiL~9wB11D>jmii#N+VbuD%dn-d}GDNH8`'
    'TdeN7>{FPn)lSna0WymsKtxV~tpRQ8kDTm>Zirnk)T}g5(UjCgveNBYZ5)6Qx;yP}P!d9fhixr<1+HJ<YI#iLp-I|Oe8|i8m'
    '=3;cb+-67jL9J5=_gV{~<eW|L9YwOTiY<hixC{q*Rf$-DDn!A{fEoIQRMe_0cHAO4tPLfw5%4(xY4)P`{<~(H7GU{qU8wv7P'
    'z6WKG!IbbKY+F`97}i09+NupwNa`Z9U6}GSUFeEWOFobx^n3G&8=!dij+r>sNXFu_d%p31}1^=>*xrep6I*&NXD!stw=3>Dp'
    '$v4z3m=)a@(ht?4(Dl7$}22s2&+v)*22#c6aw2>x$;zHToaI4M4K}YQ6m3#lT?r7v^%9VHTKWf~&JOx{`2EEhGnE^b<k$^NM'
    'z~)(C%G8-6(>EyW1YYx-u`gJ{TDz&@Ec8M}WByXQ7>!PhLP;#*<cY?-ORU6-3~Lu~5G7yDo!Vo3h~9j(au=@<R$p7nEc(`<i'
    'QyBSX;OOEUd{A*w>dAckKo46n9JH95`<-Ys9@wsktAf}y3|HFj573#~Z8UtPiGDn|){=h2kvsoR!os%-@6y-E3JgZ78V7dnk'
    '!!RL)>=0xNCKGeY8Xb9LnmI?y*7%$tvl~z-Qaw?+KimeBbg%m+1zta0^{4y7td<18;C$qua0y*QGiO$4s&{_659kzSp!-$iX'
    'PvD_nf+gudbn0%;XNU4h+Ml{Kmb7uX^=P3KVl|uc558z9%@>$!Uz*euk}UUcnc}vwwCl6c!m)iCh&Y4?Q{x(v*VM`NFYIchx'
    '}*0&3*S;&GqM|tNs8_zJBxjjy<=kpeD)+`_6u@urJ7F%jj5wS?66YYWj>lqKi*fv$0Rijo6YoL&+CP=hcF-oO{8cagZ;atoZ'
    '#Fp`Yu3z7O}>p|JquWB`6lCAbT%z$&&E&_0?0nTzT)Sb#mqYmZ?>IJ|V>fdpKsbOPdnvhyS~JL!!HL=J{-7H85p3PT}$=5j2'
    'f4{X7xz{CQrcs4Al)`jEe2qk>dZ9vT1+x)3P8IVX=&sS*C6h0LYH&I^HhLud5bol=X{F*<AKITkIsN%)62kT!C>9c8rTUR?B'
    'uF~h`>TG_p;ESvmJrG=2fWxigN9g{&$^jV<yNrzi(1urzxG^@9Q8bJJFZZ_vGWhYzB<^WXpT_w73^nuje)|+iq|2)Gl0xMYu'
    '91fZ7TkuXBB9a#aQXTSg@A9^=hit5f5N1?JbPu+VPQ9Q9fkm!hF6=OaS;N6LS!vZ_6st*s8x|5=8YvJpVedbo;%}j4Z}wrGX'
    '-~R6fTmd?}`By7=g7rXa?NKM!mO49OWjHS<IIL3(4KlKz9a8jN8%^B3CqN7tL)LKu&h1kags_VkcF+e;i3==m2CZBQ0PAk@t'
    '$^I(%2`3iNb>E96G>ew>9EOzu=-L}aT#;eNgSu?#K5b;2lmR17P8S^lyAJ;<d<@9k$7vckoUTSU(Rrr8>}=zoq^LhJ7*k2ix'
    'CWcrAA>>demT49Wqju{yXS;fFfXb=!0dKsUoTrO&_E(IjE*qn?tHn9;Ti8J_)3%a%?-~COotf0tMnQft=7r*pRj-1Nr=^E8_'
    '>~G3K0(R?Xzb5@**)3g0>{C5Y*F?+5S<1=;6Cxp9R5A$`2J%x2iY*oz0`&ZTgpw7lZ2-yT>Q|`7b5sM~T`lY})!6RI;V`Noz'
    '55Yk`EX<MOI)}N(L{}?7rA4n$R@!kNO$ADAnCV@t|^5^Yxd*V5kQI`30foohlY-?k|RcWMth+?g}V*xhYBXscFF*_vD_w{uI'
    'PiKP6WtuOh|omYEQJ82|4yV0PA2amhjZ;Rw_m<tqbW5{tdO5p>EVm)v!kflF2a)Vt9Le?9{^eTO8z*G8%1Qbm7=2IgO0<I%C'
    '7X1N~-Ujq6aD_l^S_nu%EPk;r4*oCSHAv_3;-K4?;g3-0Vtd^8ZOnyC0QHCa6OcK!~hD)8yH^Rgk~EU?XHP1u$>tAz4Ds#>R'
    'brgZ9GyH%Qq-eTnwY;yvm(t#h;DxA-&u>;InYS;fMQNC%$YE-LE#cg=PVrzxvIS6IK3Wsmfu?iK4CDLoLv;@|cf_w>tvA5{w'
    '&LuBUSb#q;I|a{j$aly3;f?gU*z8-fz=KN25CjxO#m8Mb+fTb|?P;27MPhVuasm+#{#uWxjo8D>rtyKx^&dYE9!)-KZR4<rx'
    '02jw_sxh2LWR;Gy7q7bDcl`bxd@^cLsO!_&yNpWO(HbKiQ5y_MQU%XO~l&6^+lqb`{m~F_)4kxVuXTq?|gHHfxFLOm9qFT>g'
    'kCro~G%f@t&0Kmtw-3OPXIhAF8}|m5<L=pihT>JbWvBrZjqtonQih<$V7@G){g)*hT`X_pGrvS>0+&L$7+v)OH%q`2`7TEE5'
    'JQhu`%>oNqa_uB5+`f4`WR^>Pg1Jr%cv1GP@*(YH+tcIUR4-F`!%_t|g?#2s%iPB!RyQ$SN!(0Xk%zjr^s@YlxB07>$8pm57'
    'n6!Hx8U@4|6i@TKgPnnUqbn;KyPLZ?&3;eN33Z?8|0$|E8wjo8M%sqV9tz5klglDh~RXy~FBGEE3>GWGbc&-sy;J#68oPbkb'
    'ugi|RR=ZwJnI*L0mp6=7(K}u2#G&lHrCJcx=uOA8VBL01DmZ0aqxVK$d>R0=4duaV+#|_{lCC4im~SS8ouO8(*jXZq?6EL-H'
    'aN(j@s<;f$AX<t02HNPfG)hXo;pHigFp%VY+H}*Ly#)V-hVE8Q^4&B8`=wt)7F(E$dEd%id7ViV_xphwSbC>83d(?keO$6Jq'
    'Czy*g>Wg`+nVGsKa6ml7*f7yI(9|c*WhH3?IR)vNB%Q(ECY7_5AcWvL>+j&rwsSa{#s?cWUfTi_Y#cl)Pj2)UtKvvJ-;YKAM'
    '0Utlv&@O{emBQl8B1ZKwv1`;-eK-~-l(&Yet3QJwL|Q@#(OLXH#3oPC%S=Q8#8Eg<i<{ObpxuBSWb-2~#Nf@-3~Kly(%n`&5'
    'Cxg~|V^I7w54yD1mTl+r{u5H(fmfm8s_F=fIX;c|Hs<1Ao{52sAdU@!knzMqn<&ChbGPi2d`rASIV8qPa0rVnk(Q5jN5ullj'
    '<7!k)Ccd^ZqpY=mD`2augvsI|y_D$PWNx%Oi7w<aAnV^xO0;EsF;~QgeH;v|s&KB+d~a({2u$f;$r3#bq!|vl?JrR$)1DO?W'
    '%!Y$!FBi&yHRp-hTX6JA@0<^;CHNVS7E=7kZKxbp6!8byG5w+Us$40#MAOU^h^sxKdW}v99fMt{SnHwa`2c$R&gDQgsQljkX'
    '_*1SH~2Bv2Ux%&nnmyg${B$AMsdvkOLKVT}gpxI<hwA@QrhDE2V9<Z9JQI$jmYaROyX?c?fr@#he8-2+ch%fTM{YE2&Muvda'
    'N%*P!X<d*Y}&1M4$dryC4cnaH1x+dq!k#oE(Lu{lYSmi{Ex-i-_tEUS|vK9Re(y)1M^h_*!9uwR6AUUW+T`^!URBqF<R+&^q'
    'frTqYLrNOa|8K5%PNEe$aXu>en_=DCG3SNx<2B=R-a?{EfGk)Kg{JAn_f?&J<(NLbDQ|}~B2<OY*s(WJ3K|Z=-Kn~A2(Z$vC'
    'XIKP>yF`R>k*YRfd4_tJ6Z2R?7uL;E?V>S~;8|$^bwM{YTJSxfEb^sy1Vq;PyGezG0l(2QX%SD5Qal8w1ymUS-lhDfhUbisl'
    '`xx&c<hTX(HW*gmaNcDORE;X&69{B*LTh&CFKeQp`$oqRh&8rEn7{~pqw@+1R-ToNYK(_I1cSfRRBz|1=xBT7q(7DjOZA;GY'
    'g(_#xd-;a|nz0d)~B8^2E>rDVnP0niw5|VZH;b&31r$Py#5WUT`pLOsZU(7KEfwI7VA&D|o~$DPW0J$#Di!yGnTX)xD2<cr|'
    'JU2HJT<J4A`d%w_OU)5xD>maJBPa!O^WfTfk`n@H_$MU8Wc__e4%`rx&nevHr{aZswDbt&EjkymVF+eH7K{t8Shi|<Cp)y8p'
    'N!(F|mR!i4_#4*&2*&}v!dHK9;J6)G);YhF3Uun@7PU{Bdx_xn7y4uevrxroIU}c!*zs?oJ6+4ZEY@df0I23JE5HN6Bu-yV0'
    'p^9QT=`N90wZZ(}YZ=!HbZ#A&2`&fVClP|E7Nqtr2@~yA@~_)Ue0_W$brOc2lhvFB^3MxcVlCo5f<!E>qL|eI&{U4!aQ56}7'
    '-}vjiK=M<jT&*)Y<>_12@wm>q@9JquqJ8|e~;$1GwVJ{@k7n?iSJ<KwHfp4GPpS0YWE!HQhJ@BPutXb?K!q~_&gah3C141lZ'
    'N<X$c^N^2YGn-vmBayPCIi=Y+kx*f8MToW6M-@K>#$u;jhoCyUK(i_;QSz55pL_dOkPl8sJ~|1Qc@8Wvz$-JboFM)+_Qdw}u'
    'oYBFETepUYxG=5v9cm4^17KtM`+SA4hwMuFWr8)2R=!kQ}{SoMCZaAY-w?0ALrwlJIeSN4)SF2E=9<9yTXWyn)v=m?PLvEno'
    'b*|^@L+tu;_oXW$0ZNm4{)!s2>=e`g;tQYNZQay5`uU!lO4d&-%Y}ExrqPUYvy2S_+$VI1P-NOm7Jw~E<u!*E6X@=KAwCU;)'
    'B$G;6ClLl{U!d?r&t4TBsPg{^R=H3dS03JPgZWo%1>_zj9PNj$r7bHyR7aoyAp4!5izF_aNWI!`?`cU6k>!1qZ2ytdwxRdXL'
    '#$7vDzG|zFAAWEZQ=2^7L1JY{<|F3Hc0F7KMtwxp9<cQ1vDnSJIyk>h)>hI1y2*uuPoKA<2W7%jqeEKmf6^hwH@;aZg(FLfn'
    '^}g>kj!f;Ol%NHkW$a(W|YkWc)#zT%FIvyX=K~>H~XftNz4I19uqi8Sx<6Mj#LIxpNmz$QzB1j&vx48pjSV$dxpP8!z&Dt$C'
    'bje<&MT1(_(|Q?S&770~V9Bwz8CSvY>GWn57Vt_6EKj+mTSo6_iPsrl<wZ+;QxgdCGR)V=gnu@AZQ^lGCa$|T3MHxLJA6GHp'
    'c(P$DHBDK+uSG&3-V0X;^KV}cdTAZXC2tN+OXM}1<-7(G)6Z&G(Y+<r=>pP<Oi1)b?c`EhkssRAynFI6)Cx23IS4&+(K626*'
    'K<-iMR(<odQMn94q&%8ne7jmQm<^E5`pWPQhqHXe&U81FYVMFrq+3<Lq&nH#DOzm^waIwIrI2>UVTs-4;toH<vyTp?_zVoo='
    'Gcc<XQ<*v9e-YLX(+C&)on5BGOsuNr4iE5b$6B9xYSQl86S^q2MZn8z^tXgV7>~T-3Y4PT~tMMH~@0t^4U?F(MiXm2+AO7P@'
    ')>IZ=#X3+CDHyVs#&gwOo=z7WgtQgQmJM#fGzyi*!yg-w2qp-RPXW&Tcff<1Ya+gO|o%yN9QXfy+~pZvA!uFG!z)fWM98@~v'
    '}DfV6aHsDNaC_Q5`_dF4?0ro4eEMKmCmQbai!=h-s-8u<2z-D3|?JY%CC$i!yPL%Jc-jS#!mI#J!R={S?ketL}|fl`Oaq%0d'
    'Nd%d6%9zxYJ+>AD`?2F6ULBG7)DjVmWOjVMgj(<htjquDEjc{+lu|9Wo)$d?=Hu6F$(fNP6eH^srsBdizif5fj%SbpQaIzI)'
    'W1<|Et;p#|h3Tt6+MED)DuR?<1{720=XYC9eM{w6gWQGiW!D8^;4mui8`Ei*#;Wv+8zg|=jTx{ruWk<MGACY17$)osbzg6f;'
    'cr`g#@!nTyyewdLP%gL=Vmk=Yt-6j3O@Hhu{R|`E^4H=FSUzSrR*jMz(0`gAQLK`X*xW9p?i7B=~$=$b`TIk%3?GCf)_035B'
    'dU$eG91E>8B_OTy6x&5T1f&_?-809)x>aB6E8XgK%9|-j7>nX+Qy7Ww!1bINI8dFg~)hZPW&6K?stluuqoU_N+xrnNa1cT_#'
    'JRFi<3JzVZGN!6g4U2I2rq(l_&zYQHIkAq&~orwfiN51weWS*}e3zdNelv0<iBV+-EEw~>bf`i%7>LqcF_O>}-VqeIr(sru?'
    'HjelFJ;9S1N14-ojUGM(y*c>_kZ3=fb?(MSN5h$d%#-5>rd3+i1<RIY4Yfk~97?(aJVroVjN!qC;Qv)u~?sAWlI8v8Y>?g}n'
    'rLKbyEsjeSPx2RWJMe~<>R&P59U>p%SImYRlj(1l!zALT4TU>lZ~BDT|55SBJ`tZuEOVg2f{bn_hk-|D+h5x%!ud6!;@iWV6'
    'fPr9&by8_3+Ajp0~k^j`uuCmy7#seQVUBmnufFpSmioQ!Wt>}7r8j`A1-LBGV=(G1<5lyJdQfmnDJlKd>T@~9)|~#_d`Hy$I'
    'SsYxynMw>H)15l-z(1rK&dMUx$u809f1IEn+Y>QjK2Avmt!P$b6!6lSu3lInVY5+4SU*K*7~W{g0V`cBX-%ruvg}?A7A0Heg'
    '+Zw)WfA!C}h)kLm3ffUVnH-;?vQe3MxDl=|>Ns22_D!uSNYod<hiAYf7#Ge9gbowDEE2A0pQ!6H@XrkBh9qsB)<?&q4>AwhU'
    '@j09mbEe3J~Ep=boOYl`r!@$9w7g7@q9^;v=(m20~Jid?i37=6=jxt;EWY&@oA(S3X5+?PuCJy^@1e8-E9S<}L1nJE(Y>c{9'
    't_FSZYD5Fl=_x{ChtBO{fL!JWu>r|r@R+&mw*|?DIEgeaHjhE48w8!pAj4;E7{7KDik{;O4J+2UF$=Qu5_|;jwL7N|Wf^is*'
    'AM=ufiBh8-fB-fdW3fsXCJfcvHzMV?mJ`Iv`6PvyrgjY(|&vUAH+n4HxM!^wm+?_eK@1G!-A_T^CBzKujNE3R<Ab|UAsAcg^'
    'XVE%e=;g&m;jlehs@PK2uJLP2#Z}Z%0^F`08BY*~3tH+b3N(i$&S=ou4P%0;RN+A9u|=eJs;%$GuC<D5B4FFCP}Gnt%_qfKz'
    'nQEdB5B>vw^=`v^e&9_q5Tb7gT>F*oglLSYhR@owcnY0cA4I71dupgpWuGg7%Tr*=6Wvyu77h>2}3sO2y}u8b-}t;c0iY9J~'
    'd%=R8V8S=G5_Ajs&c#9mQ)Z@((64&!0Au&x;yDi_>+#IjS`n5X*F!35|<=gMLk$gmH*e+}RdMGnE+Cs!*!nZ41NA1z@avFR$'
    '!}J%lCv<a{|2n1AZeW!8XO;N|7`cb3QPDAd-!iND2!pd3kDil7+Sl&0WP?3FTReV$$Jp?0!oZ}A^9`P=`Vu25NsJ~LA-6JUE'
    'O3Kr4Il~%P+{OA+2K(<_UKu2sM;R6zGb9XH)A^G^u3d=V6!1Ec}7)<_;LwaLQZY5L-Y>kIsd{RIMFkK&(9p-H~wC0)Y6le!b'
    '=aUY=lU$D$Xye3~3?F!YY;=@FNJ7)vt?mN{1i|5K3!|hyB8fjLwYEPl>f>5V*WpSLo=-PV!X3;VI(90Q%zb5>koSM5n<)4N-'
    'vk|8szG?~HoVg+8m1UV)8829kR23}Ht^&a)hmgCBfml<e}MxpHqmMDJe%5S{Vxc2uU(co&0gcQZwooqsFz79AWF!*>F^RxC}'
    '&5W9>W{8o2d7j-%kU-19emd7|1R{YX&`JI?RoVQRH*|^^7WGLjQ5vC3V4p8py%nm8Z4=a9tAy!Xj=z%sNL;k<m!<Y?vW0|J#'
    '4BG}Ap3ypG<@eJgXi#YY3c**zC^0NHw`V2bVUZ|Q9r+4#<m=|43r2Wz;^zmE;I5ADa*>sTBwy*R625rYQ5DyS?=418C_zB+F'
    'y7jD_=O$0gC4%C9<p38W79(opp$nQRijG)Fjrx(8T{3ZVa9ja`@h$=C}+J*DKp-BKufO`P2o70@r^XRCaY+fQ)kizlnEYe_1'
    '|sfCQS3Yo;ghY(rbQy(c~~Xa3QT)lj-;E*ZDE;@Gn1S{c3D>VzbBqF^mw_zcosf+0lRiV)-iAREBhbJ*0laOBo^4B|&Vr(dk'
    'db3;YYq%z#6w6(JM&5<w(uqFuQ^>ncPp))HeNXm)OtTPYRK1y9D7aHu@_sPW0fGhbXJbH7j!g!~ya&*hIe_}8fm*|)JmB{<7'
    'zupQ>%a=LD~j~Mbjci=en5m*1)&(5Sfo3UU%6u}o)g=`fnQZH({gpJ4i0|S3}azv7ha@j4T+1K;bF~ZXhSBHK8fQ@<fCz_Q0'
    '9sm>O$>}<ikI!)G^E?SeB&;sZs_lboatfIvmVG{${NcFt2`2eywso=onIiG=dzAS**Hi8`Re#CLksyAfXtXu#%HP4>=`aH0Q'
    '8THA^lza+AeWk%ZM8K)JD3G2P>i5CYFAf}_DY5N0d7Nx)+lHq47znAqu^pUal9^O!iVF$hsjLJMm7`xPlEjVb|%fr1!=L-k('
    'jPMj>BflqsOi@dm(xKQOzchzT6=C1yqBYP0Elw^w)Ax<ZF9GZ!;CroS$-pc4^ng{_z50Mff))%v3Ft3r)gB!!2D!F+DI}V#Y'
    '8`6B|BAsSp2-QgsDq1o%nxh1_TdmB1uh%6O6%YB3}Cq(#!vm)PAuv=ESg<Thxgh5)Xgo1oT#!Q-nI%0(;?evek+df~1t3Tvp'
    'Ux>~hXj|7i=F8|Gw6LnBP=mQczX7jsOgD(nn5Kt%trfnS~&(u0uyD*R`H?O}Fxl!g`oyOiEllKwvyO>0SoZ4pQ+l<x)7%A!i'
    'WE@(JTrJX9apv3vs-bO@e>$qe!UR;|6t1AM7@h0riYPxq1ebg$))%A<$BcG>An#lG?5E@j08!VKA{gitYcnyY<T3AnE`YJ3K'
    'R3LplCUWI=q?7C%zh_;cA%BK#6x^WzYQz>sOXan@<#ZB-Fy_W*w+HvVH-$qUW7~RsjSOvX4$JaeU4!~<##irHh=*fvzm4lt^'
    'c8~DYJdao+Z3{%iy4Kia9?hP+qE|#hJe#`=~1>U9iJq=?O0!T>o^AeD{NHnr%Wyc%}zAe*GD?I?mrI{b<IAePv$1Yv;~u6j5'
    '<EQm1#nxY32deAIW-?Z5H4?ld{O>g^^DUtNl+am?D}u4IdqR`TjYa+0F!Jg>08)al_YMhZNK|8NvGXI+T04Bz4-px4rkVqWO'
    'T6+_W=aCFy=X}5jIOS^xbx#N&U%(~-F5;i4*N*yko|CMZ|HTBvM6q1WBD9a$OKG3Zn%|90<iP`}*`2k!(DHBS0KiR#yY@n6-'
    '^D-<{f%F7u?gp@Uof;phG{q9_N_YfR-;9}xZ#Uxut{E%!O&zX50+akO_-rA9S~z@Q94>OG7hn+|*nN9WaEuSRvbfOz-q-Th6'
    '1Db|I`6Xw!V&P$_))6ejX?t*PFp&^p@--~O}q<X6q@$+3d=H)#lYA^H@w1_wVKz_3>+74xhJ~Ay_&9@Ch<5e(4Hs5nN}SOO='
    '*D4chQzqn%o8)wDgR>ts8%+48=1jhwa;<z?my%VgrvOXUP_BMV9;F?q36*Zlt4a<PUP}MIG$>9kP^X=F5Zm<uT6KMpqwoY*9'
    '{{A5@DSx$waXT|I0-TP0?gPDXkn+8O2%PO_)+IeAyd*WS`L3~aTEECY{Hojqz))#aWxuNB;ak<D6oa`3Pd_>JH7iJvW<tGgN'
    'h^-);)z<>M6mEzYMC0#PmXRaWK0DqQ8;~i+~keuxkKiuAF8v({DI*$*wRZV+Vi5wVQYIz`Vp!Iv!o$tHy*6`@;bZ<CH;TQUN'
    'h~&r5DwCrqqy2F#8dTQbO7l5Pg8lt$%G0M73c+Z~{8}#`A!F<(o@+?Oou<f2C1gLV^QOLT-NU49ou^6uGhtA@0&+Me;Z3&2i'
    'p6Xr;;C;~f%vQNVBj|^@d)3r?6~hbGixszRa!-+S?M^GTKQZ5xyN);pZGqbUMHjj8_e`_!t!x_4<EkiT~c`4pi<N4D|*C|0f'
    'rF6X}7iVx=C*5x?2g}Ow{3xXgqE9j7n{8cvW2vq7rY0V3lYzEj)`YDY;JbzE>Fp;t*>W6pGo1OwPm(&uxP*fLO;q$;GW_>08'
    'cs-WP!bLI<{mN}oN*OUF(PpGvvkocjSl_*-D1SPVFq2Ag(|H|a2<1)e{q<8I@u3VUpz5!%6^eByIoJl+hV@gxVU$;G)usW(8'
    '_w)ACS0B^P^!W1Hr5`cmxn1&b?sSbWPAol6pYF;2Ixx#6E@SZ!#u0?z*5zR6jH2}rDZReB^`uU7v2^n#B9$bvvKYALV3hwDK'
    'HEYceOjhsAnasEEe104}Z<Mm0Q62B0mYJR}bjVp&1gm|YD@%{5#PU|mMP}q|y<;?){P10$o}dQ_=&p@oJe&1K)XGs;0<FBni'
    'ym9|<Mx+??dW=?PdKFG!vT7P)ZGLcSYRHr62=A1vAMxxyzXoRAf0VA=uGaB>YDgX8w6jO^j}UmLqAj9s&x(7HF_^fP}~{k!-'
    '|MhvXEyGBG-%0W70<?Tb-E5YtT)rOgGC{PC*6-g-?y7MXhNO$q|l;_>3T6;}5@E<Lyyy%6u*Gjd<&YR&R+0k=xXye$k@6Qf^'
    '(HUm7ZLT|*>7rq%s){>OG^oMDAmxhmOC9DDxNu1+U$B4n<|CItE^q0@#YoMR)u%b7j=!1_BeJ3B)Xc@Q!@{y52|L2|!>1!Z$'
    '(B-~!y-0S0Ns4xu<L>Hgua>TIC^T~zuP5-04x}rwzCG%>6_-wV1e(0iBgbw)~htQbh;7_}*ul&po!ZDU0752hD%M5Td9^D@T'
    'o;Q|t)u5$Ap09xY>n<`1;%lSfH3eLUh`owwv`tKYLM~|u)6?Z$+h!5#O*>Vp;amx|E?sab2CpO%=k^(>^t^|3gQaO&oA@sJS'
    'z;Y7o~r=eNvNd`vo1jPE^E7o`;J$ex}NA^zYepdY=@&(LmA#URHTv28=<FqUS*)nq|HkVi-gm*^Y?~G{+Q|{)ubK_kBgh{a`'
    'numdTwplq*s$nlJ11~WPi_&o;qbrBf>XS43m>Kl<8&=4xVs<MuEm4=*pU<7ufZ>cztn&@dKb@aWco1X%9Yqg-*si+ZVfb%C('
    'xY-t(l8+!YxyD@1>1`VDVVp-#9<tIc`ugmic1YW{Mp^q}$11a<wO{BdCpbNlB)>n%Gpn9w}Vz}nHM!Xi<Q*-IL&#j7?6Rk;|'
    '_Z1geOl4y$nmfwO}8l*+Bew%^_+G{cu++!MrcMnl*Jrl)#ww`Fk#O3f%%)V?nNmaFA&=r~R-X8nvh-CY?qUm2`9ViU&z<(az'
    '#whcNYhOQ)`0M8a$Zx}y{0xn^QM8FbrnCz8%G*b+*~fgOFCu};Yjb!s4>@r6)v^ALN9sqvAKY78bC9eAkAOj~{I`>LoLBKEx'
    '2+5l#7CovJbmf36QvW#u!=v<S}>Aw?z9uFwVh|2e;1H8$ER{7E+Fp1H8zdR3)pb#*^<xK+^sTQ5<1c09Z$+pf@~fwpsV1aX='
    'zn0FZ<m-*9(Xg&hX$OwG!2I$P3kXvJ7kVcWstc)&QX9(tj?N!-(<lu+g@LpBu2q15oi>4y4u;Y=Yz<l$LKRQQZ^=w?#@Jxlh'
    '89KY`cqrR6(a%16kTzS7>{;5D}6%q*Ix_jZS9I34;Un-0b!VLnQWchk!Cm6g7B|4%zJbJdJ#^7Ws!X9Q*ZUwy6Ef%h}{0Rhu'
    'LEVf2%5xZwm{Gqo|8YYoz$~J#0L%KmRD&T-Kvw&0h7vc2c^QB}lr737538f#vkASnr15`~5h50|C3R8NaBF3rv64%*SL?fR9'
    'pYhnto{d`*(=j8TF+ME%YInxgl_V5}nVYWw-jK9ieC+tqx#dTchI5MuIAoAs>WZ4!=@vLY5YJa9NkSj0rrqQ(2OX8Lf@jIPa'
    '~7V!;3zjWKAA9n--J0ZItO0!^%KB?rKN(QB*0hAgj`MI5!D5_(j;Z4+gnlkm^uvIV%+=><?ictHvy8aVz}u89-D?Oi_Cs8_?'
    'V;kEpXf|>Tk*XVAj8(8?4%7mgBYN$w^;TLmCl|2!j-vTG3)w`pK9WL<Db-N{0}SBtar(s%mYJPqbV7LS8t{(Us$}vxL6Cffj'
    'Xp;@f%0N3{US*Eo~z_EmWVgo!gcl@kbIlKYNzO&AjEZNf7_8m)%yK|h&e(r~|-b!AN_H1X71uCW$6wj<@fbUc3h;HBBrV~&b'
    '<o)f2z+PNo(`Lt@qJ@~$u4ogHtsY$VtBF_TL?Cn3BJRnPoNzL#5s?0%EVea_k_fh<x4j&@;R@lAld?y;Oy{{;$j3WZ9Ec1Ki'
    'l(EDR6~lZb^<<F=35nwN?@qYYHZ-=aZ<hl>`=Z1FbxLXJbo70nWFfJZ;MaTVt4540{r>e?l2~u0$hnqAop<z&=-${~q{jl2#'
    'eFeD`5f`p!{bO>i&BLf%+A3_bbV5;u^<9V9Q8;iU@V0&D-rP3R8XiNc*C?}E$PL?sa2R90UlK8OWU3wN{1Qr=BpnYz5*vT@i'
    'C?qETw;<Gs|sLu6aWj3KeMFytGRd%p*Kdy7^qdH_{`b75ooe<Lla&>cLVBoVV(jdIZ6Ak9_So!2m1O_XjftAx6=JlO~aW-bb'
    '0AomYvD(|laxJ4l3dNw;pp%aYt35J-~mmw(z>=#5CtXT#<!W-M=55PR0#zU=oGDQAZQTl0uZEeW}Oa{=RK;s-(eG+=o+#}I7'
    '#{|3}El&_4?;8_&<S@DQd7qeET*;o280nDsKaQo>D^10a0Urm6>bz;c=EHEzUrR2RZp%mj$r*R>00dZ)l%w=t<KZx(Yy<PeY'
    '#9Ss1w68<r;2pef3%n7i8s4@FT&)0mG+gDz2e=fJux}q1Pk7AKeTHvi>cNFt3EPM_%T<4@nkyshnDi)TKe!J~U_!1M!u+5Nv'
    'a}RRhb)97A{bkW*cdT@>hT0jqVE7#dm5qG?rLU#u%-Aklw?1lQU-b^#N_3gkqWn_eE&G*Xv*Bku%kO&{q-M#!W7!bEo!u_vy'
    'rZX@s(Nud8VY$v_88fSH9=fb7QV^j*0<BaVc4>QB9jCfk{;XnrBQqS5yip#pc#B!~#~HY)dv??lmfl^#b!ChkDfL3rfd)ggY'
    'sEt*$^lSDjbN7nh6xqND(N|1^JtqpPl{B4S_aF~*=0EF*o4_@Q$HwW=>1b-B9`wu>_5gXiYp1Z5RV%rBNUVuluia2+ThAGxB'
    '0;fL}M9d}T<&$|?La7Z>G@zN@(doeNQ5!pEkT^xKKAYt2LWU3PGicLU1QTKh6gPUDD_&I%qa!l9*<tqedVKL0kYdRsnDghOE'
    '@(D<SuC2c>`W?6L1IH|9;~K-eV+TBaxruA~%15qx7Iz=t5G&ci-;i)7s3pajV+W147NVIo0BK1$inf9?b2h};;UXqg#8C252'
    'fY^G(3ZDaWdLm|Pk1Ec3aLOTJQ_=*kQMY9&K;dOZ0sEtYP#W9U_jP`BnA#E>M(X-9vCzbH4G`*Fyip?jjqdgBfbFS!`~%tgb'
    '5n-M_}(@$Kq)a;K0Sm6mjb;pOZeyP@@Y;qgRT1yP*dRA2MNp=wy5F3HaEdVbx1Bny}bx_@tI+Zr3d<RGFIAZ_Z4+&6&UUQ+P'
    'jwH|wG=+nned@R0QrJ!hvd7mIt7(~31>Y7JnBlGYVMneb#3rr{Ic((JglH&X2_bI2Y4t~!r-HlY^pggPY(QOjq<d5m6wq9`%'
    '9mKUlWS3^3JQyX)8&Btfezp3M_N=#uMRl2&9qH;+I%c*48v5J&2zZfAi^BX9#H>G}jdFGPtL4~Lnos9&5m}7=?WpkT#vaupx'
    'zugcIxz$P>bpcl(Th@*(kb((XhMv0KGQ>g4Gpl*UuY<dlN~ID{=Gm*(+rc|rF)szZ^rO6g03Bud+`?80!kYNo%+<*_BU!-uz'
    '_vPkPdf~3c&QRa|J^X2iA3<$3-Wu>B}#!?I|70D(#fdtzx8g%2?{M?pZBJ@qmbUt0Vk{$TtRaTVHvSTathUjah<JjP3eE@;`'
    '_w;H|W}f%qjt)S_sQvyF`exdIW^iirbqLQ@PaLb&`bGf=Q()EjPu@8Nq)<*_d%O|2a}Yk`EgXTvo8zYA)^9*8CQUZ=7YndS<'
    'wP>#oXY8v59i9aU6~v#&LA&m)<O!8~PaQb3^L!9D4^^3LEw^*BrBp%gtEu_~;QK98+>9-@XjG&TK{otmL6Cd21`bpY?bcL%A'
    'ad5HXuP`Ay~FV0cfOc1U!yZgcTvY-H3Ok`8JvfQfEG+DIR0L}(kVb&}y$44^{u<sdy+w36i-qsy!d4i-F=U+*_9Oi}?Np9##'
    '`J_}e8@KB75lS*<JwW-Gz{w$T1O307x9~e4fk+vE*;{4RHar%{as2wWiD2mwZ2moyxHj!3bB9$bZ~3)+mpYM?iQW+!qIKMWQ'
    'l38h+xm$uLUS5I%8MEZarE5NO=Vv%pp8p@b#oWoDlORL`0-Eo&uZ)!2^^(X_vsizV)^6zsED-@Q45>d@8`1B@6PyISS?S1Dc'
    '^(>0ow$Q=+-q*ilELuX{R(|5;Bf_YPvrGa9oMwwx1<>4lUl5lM3k{MVPbe8HmX0D-rddoV7<EQiv{_iIemby&+Bjh?2vgBWv'
    'jrd4Bi3ekUbr1<Sv)*0p2r9CreF2zI}S+thsW!0Z1-^B`BsX~7nT&UPxg^JIQGKf={k;$X}6B7v_R)T+r1!rmiS*lk_$I<Vy'
    'kjs=aLe%+Nxu%rwVvgS9?Cm3Onbh@qNrGyHE&BX4E<@md(ZaF!O`*Otaqh$Sr2|LTqB|RDTxLoHMm$Hup$+hU(Vk%O%grL!L'
    'e$8y{5imX=$XY7{9#h>@&7Sl_Pb^pFZA*zDb>qL*O5|hIyTW~z{4zhFKplz^RumVbXMU&F$MCZokA^`UTKQbl{|HK_SM`}Bt'
    'hI>L6i+m&0RL=W@7ff@J)!0N6rV1n-Y3>?_f~M<9Ze7>vCk7x=93!CZ3PK~o+4dK=SsZ4uZrAD+5Rf2jDIE+?C%=f#jfjkU6'
    '8kLqwuR_s0g@X&kup!di|WrV{6Y04dMCU0nKRglIhOpsqst-R6h1xEg3Q=r!;>Et0ZgPq{%)A1G|*wa@5e>`ieh)oT;kp^|^'
    '+Gd`EN%pUL&iUcLOY%QnvGN;?@3)C2l}Lke2yEx|K)V1EVW&8)*+ww{yFvv|xVE@x35SG_Y}j#AP$8pNGQS`Vm+(-G_xEpjK'
    '{Su&=I>iaPv8Y{#!sp4)Fh%d1r;kgHRx1PtowZ<}xisP?9x9m^VcY)0bx@?q=hMyj4K#h3z1aQ{KFx1RWjyvokpHVjgT`uG3'
    'eEk*GCBF-0My@E4(v;I3RA>U4#XD%HQq2XD*4TB(a`u^C>)LL#tD0XBmR%^iao;;J)?nfJGHdX35d%Qao|0AX2zpJq!&n3cO'
    '-_#~Wn=XkVT5HC#`$E9blT^0?zmCeZ+zoGvZlQ;!(D`kU)PQwzssjnzT9u*F=NMb`x>%j5^{XYBLOsXYZVp)JysSbuwLg&DG'
    'Rh7q9W6|to)4M2Op~jlPD*TD^|?YLlE+lys;zXP;iBw7pkwSeM+JR>WcnMwZp(g77~CR()Sfc@g0&3xR>x3fVtv69EGLIfsf'
    'f>g#FemT0{NfMgxx$M`H?uy4P$%fv4I1Kim!yl9e;57+<5yLBn}jk(*r3TG^#o;BpEpV@Mq~#-5Z4?a*@~6nzG1QCbe`xS{6'
    '@#N`T+Gg?KTD1}8y>YzV+s`F4eY*KYdmtA<zBvE^<UvM=+qIQ-1YXInPFNBU@@xUk|py!JSL5hI8w8{66H^`g;@6#?9T03rq'
    'yeridxI1l2!$^^1nl8R(OFb@quJWZ7vY43Y^8Jvwd366hi)PjSau64wE#U##3m0MxjD^z{+pzMtwY}1I24ww%`dMnKSb&%jO'
    '@B?smYZgoyoOg)ik6m?J&TjuFQ1z-)?=RPR^JER-m_LNZOX&_Z~`6~KT#f6(2um)Z)*Q%g?gv4WLC=rAMf#hEbTyxTGpUOAZ'
    '!xRyTXoyko);&0&~sFXoEH?Z;5?zf!BR`P>J3#BI1fjhJy3Nk8t3wd5lG{ZS!Rrljp=;tS@U(F~H-YdsO!<(Np?8TXSg}AWz'
    'v@(U^q03D$-qybz7Sa{u*uPEx<}>|Y3e(_R$bo#~drTQt#5s&Lu&>t4WZ!8y}WJiN2tN)v6Z=U~Q6phR;q70_<|w-^p0JDqn'
    'zDhY7~6N)^C3nthqn%&a`SP*%wkOCR!5~#MgIG`RE@nWKvS=ZG|`Z{5^Xc(bjP~tYT!OI24>aSFF_%s2s_h3<LIcbqp`kP)J'
    '=HRhc9azvf0Hp}WK?tYPcgW#_sHYlKR4k%D9wc{!!gQ91dvHa?mp9bOziY$xovjUNjv4U*f#5I~7X3)1vMfY0Qlx0gI-v$Jv'
    'x_a`w;2!@Av7)g#svQ~5v`byt-!aeqT;zMRP~E;r|l!N1(D)pcF{YKBp%P3*C-c}PSB52<+NN8|2Ku!6m?jf<$JSl7K)MnnD'
    'fz59}Kx`<may0o@K@{t!<*G0b1*|uF8K%(pT>-0_$dn0}(jT*SVhpmoSkGvQOFaf7d}~T%x~mGUT<eeNL$U^~dpLIH0Bz4Xb'
    '0(Eq7{XQF!DOk3^8Ai@FL*Rye_Spc16>x=sBhJ(P`W8>zcb`U?_I^D^VeO!p9O6p0a<81h+7i_WIUc=c6OUwnc)LTiXrTC)z'
    '+F0b%43_*y*7}Jw9?mZU#4doyWr<}WQN41Vnrx0Fq^A0)Hh@R^~2nm&pMn*`f+_W<o+DhsSZty`uyniZrlL!8{ZbfXM%bE`p'
    'D*_bwsL|Pze(y`gA*@ezaSimM#}c}0cyfaTOI|129BeAkc>l@&PvCB&J|~5cU;sr>L7(3HVHXQ{?`^mbyh=RvzQFI_ngv+b='
    '$_n04+v3S<&A=6cq-79h9OR$<#rP}IcEOX`xf;%Vln`7?X}6F9#?f*8qxVdDsH`WUqQ7J{YYp6>}qn}>fVu=%De?dr5GNN-7'
    'LmOu-s(t8Ko=<ljTrt@#|2fCUO)#7puZ`LyWc?RJIoq(NJS~^b6{(EZN-P8JOZ{mj!~_hwm9271tAN<oPIzIjZ+cvJ|Pl+%h'
    '8iIAgIV?V;c+08(ZqbyL=_c~~qc=vF&E{@Uxx5DYDogomTONiVmKhK5#Nd|Z6DTkb_AIZukET!fnA!;siwFiuOsI~4~v{A_|'
    'k@u}q0k!m&nZN?>h0G{z)@WU<8iI?q9hZR<q<kI_mCPuyQZY_&clo{W4>)*MvAET8l2pDp+(d?At(!w!vOY;g$UM$k5fwSb`'
    '=I9_Xs)Jx{z??&_1OWs&*DB>;W1Cfi!=-iHaBMCAV0i^XIY7ejrw>6)0S#;pWp(mSJ%E54I;XT+m=SiV;c+g_T<Z||H{t?U='
    'L2?3C5hYw0s7qT3Vb6sOnt!~$`fL_YMc|k{`i&J(ZSBK1EVm^6o0q{GeDC$&_z~{Y6#P8ME`L92^o86A<|T$M$HEJo(x9|k>'
    'CJjT2qCC29qhnfSim8-iwNyZ?J9p69!M(O&xXQpRt5jg0+Cm3Yx;2=S0DlF8L*Swq;qLrofoM-SO@{M)V9oHwZEbNB^T09yn'
    'Yo>AJW+y=Q4`cm2qd(7?p0*|(N}1=whJO4L@O@NImD^R;(Gy$406s==Gql}4y`1_b}gm<#v{=l>*6iVB<-5FspS3)701R_Cg'
    '%YHHwpr>1t&emq9+))M0BrjL92%5t>v21G=vAUhT*nUj|X{Ro&|DbOvR<kz4ooNwlCfwMRr*)-JIUA*&=qiNPqalt%%YmqJ@'
    'c0b&$wn^ghMsS}65`qEZ^sQY&5l!0#DzG8OM>6viGSDjUm+&ZiyJmtMtQgihkVf(`z^j6q0gIxLzjm2E<dln<zVd_InIS3@&'
    '|I>lTD1>l!J~Y>ZZ{t!mWNaN*#>@p&fbBX?A<i+NT*JE?qjRV1Vt&T<~Wn}$ms88OTjxVrR~HWs-EobytcRdybt>yDzfA^xo'
    ';Wda;ra><mTA+i)2p8%QnO@y)F-IJl;ci8+|MqMccU00}KT55+hW~{G3xQrJ$<vyFq0r&rbG?`5-;q;_swM_h;0ZFrbF*F70'
    '9S-lHAaBW|RLA{*Tq@sy}$1;=%SdGsEsp9^NF2i{cPPG0NYR7Os>gBhG(?@%k|Q1B1c`oj+=Mn#Eu#<xBgcZRhsG=E(UJkkl'
    'flj$s7myRnvckX%bq5wez*MIM>#~x<Gveh{L15*^8RWt_vO=nl|kx5UDqoi=4Cu~?TZx@VUXH3?On0!!Rt=H`>J}u44&StNs'
    '1D*15%1x=&M#jL^&1@E=AZd)D^Wc-ENzcNlT9vDJ^L1n-ayj;P4-BA6=9(LxF=@iL_Z*ST)!5fwC7n>0VdkKE`C9#rL1|{$I'
    '$;X}g6pv5iIVIKUT<ydCik_Fb9&h5^DIJHGcf7$XEN)qG%%+<Umb;qbf4<EeJVSyG~SXk;1@F6po;nS09_V*&LwI&?6{LUG`'
    '8wnh}M`Et;?0Tq0n0Geh({^#4pVp4^nr|-YF7v+~CS242niYAHBSyzobGzu0{UzmeG#mcl$>>T&ynjJ#NX1PKslNEGBM^zqB'
    ';(?AJ;{t(3}XWC?ob;`QRU763VE6RMAfvL1ML>1w_DEEt<z?fqB!OV_=}`HKy)q$b`XYDe8aZJI4WX*q)IbPsw8@yygQaI4('
    '!tEk&<^R?q7-oe-_83m(1nkYnwGK|Fyu#I^y?)ZaJmz$K{;zjrtZ@44~P(;=pPnxe4{^Z^g!U?OqiD;*w4p6^#!6NZ4_EuSl'
    'OJ_b%Fv3LIP80D>jkPckN|skV;P&eHrN*+olAE`7opFcVaY8|3sGF(&%vthF2R@-G(L`oXT9w%(Qp)U12rEC-4S|8)%8ZP$k'
    'OI|U><;qZy|>PR*^m?zCp6a$juD<mx`@1Iw(-yCyd%15caxf@Hz<vAhg3)T{jO&W552cD@x8~UDI3r0YkwcG$IqZ-ZfgQQ1d'
    ';oJbh8^)avQ{CQ6&O>#8u8FNV{ylc^c{>m2k+Y+OAo6Z?L?HlFHwvUSedRG*{QWnvI8LV)eM<DPiS9NW&H$eKvfdn?K-=Yy|'
    'o54vZ{xVua=U#su*e(yIVdalNA7+5BC|A)@9R(C5@dN;_^r+e``cYV9E?5%jW$?*ujR7%ynYS(cvl*Xh&BrZuF+e>-p{u1fJ'
    '_@1-(Uv(?)TRT>C@6tHpzuHG&!#KoP#%3JZMBWULhq+UNe)@q+M)LBOt(xWNrK~TK7ruNG7$}f%Ebc03qQr0vE`F*lCBCiB{'
    '6%};)H`Gzq1#CUo1uux_m&F1bdl%6PVIVWz6!28CL~nr`##iPr14uP%X6Q&gsSI_HJ%1g5OW*yi9*CGwgAg@IpKcpzJ83>J='
    'Jh9VWvphO=*P%CPpiagyZi@vR_uIWtQPTo>_m~F#NuZZg+p){%z2L5H>xN|Kj363{lnyLTCwp6GL39M8BJYQ9=X8w`dubi1g'
    '{XIpJx~iyl?Q#V?tI|IouqxE4o;=+3&2fTB&qq&S048`XJ{IK;V$`l5g#N(3BCgIe%*`ds%cT`~59{^yJ>`_n9dbvSJeEdiO'
    'nK;Ig+sNnwlh&sTAP17oqzQv&^0nTtG51XWrhpqv|KyQiK`&e-`0-pH2zvKsIN;h@`SSzZ#$5hb&?<QsXHqfdvcxS{KLB3eC'
    'I^NWE$lMQRoVuOn!%u3C<=4`60=)s(@Wh_{lp=&BCsWt)+16NPcKKRmhb)Y0?o+X61WAE1VCZf)c{Ai*Utd0xsW6C+%X>kOL'
    'YX45N3^GDLzlrw@BqAJp*dP9KP2zeXO}9S(`tfol{uYCPz0e7>v4||6$w(>Omex0lH76qmb_%W~869RAqCdayH(Z4Of5k%{G'
    '-&njjc4YZ73mA3zB5t$H`2EZ6pk)PQh@0M<(I8fSMlJ{@MMWIabSdJ=dtsO$vn}}9&Nxc5(%JxyYlj;rh{@XW2JRAGS}A_2*'
    's3jN6M2S*Ua6l&e~UBU$Mo@Wa}9V8JcUOLJ(EyqU((bs(JTFc&nq0=DW4ky@eZZ6a7IoWQAAWWnsKtqOmHCW$6=7P!l0}V1G'
    'K70W&Dq5+diU1Uz9rThr{}BSdWzwAcf=d5oesF?%hNkMtU+m!QrsH8yUiF^d+XynNC)8VcUCH%7Ntjlnb0=mAqr<@KV*6tEH'
    'LCek<k*)88#O<DDD4rtNFT-J?V1H+-_Yz-hwfSwJm%^=T^6LSb`zGoWm;>U6Q0$k;eKVdlVU=*MOMaAdk@)!HHsL`WmEEXh~'
    'j^zj~j2fQuo<ofZ8LN*mQqUNQy%BEG(q3-LaRXgl^ps^BGTM(|Tc##GJJ_f$-P|{sKGK4?ZI#UZMBzAI$b@^KYJ1skS8)o|z'
    'xIw+-1+T3#YuyJQ}2>QiS8RjJ22g&4OZO%(w4FdtlEMHsklGkAc~-En;&ZT8p18SVgi`~6lNvy%bJ=@iAxvG0U>twoQwLO{)'
    'vEa^ru(l`hF4ctNxX9%}$0c(mn)ftWF)2)(@`0%;i9tC6k(Te-sTaRq!CY%Sr-3%TIlLn+@gHq#xrwC*afoj)t1JlSgNXmok'
    'W?0OBJ%p{roZm0DgDLo%M1g;RfECwlJmTD8kso3;|qCGPTV0+D3XNV=I5s3>!Wk57S$T|y_n(;23y2^ua&^<>#~9*TmgeiFv'
    'zZQci3Z$pRNKqGS`Y?oExPr<4gGV)N^an7s?uG>cU#X2h(qCk-u?GzSgZO@Gm!VvgCTI0z?S<FgEQCbq6sU{m#8OCo@?EQ)C'
    'eIfMq{Q6>ghhs;PR1<{-3-$-vD_094MI*_H@qT7L(W8av>BLhBKqu-O;&nXF;!1Z`z1Qb@S24{$2!7zEJx);K1Z)uru5ruLe'
    'PEMMLM)sNT1Tckvk$%_?H15q|FFdb`oF-TUe5atZ^d6eiC2<c5^t$+KqvD?ej={~z4TBpc3!`cd3OKeZ);@8ihIZyC?^fN1<'
    'qL@WO6}}U@p)gw7fTGhcIhhCa~C)hL{$DKc<o2jxl?$n=B5j?^8UcKY=&IP?%4iaMIhHyRS|BjJAJpi6bKhX41+$@bZO}YIP'
    't!ZDl<qYp`AvL8YL1><al+97~|@OM8zc?bl~T9LAOiusVpR+#kCRgx}IZP|t?7U`FhhL(Q0pr-Vz}7QgZLCzWB^-Thd(mg{Q'
    'GU+)CJJH0*-mZ~byJ>V?H>fb;|{&&oNB?c|ee9lEenUfV>1@!l&HxV||uHPI3q+DI2!45I(4f<D_@JN?Ig@m#LB-9sDFoD~f'
    '30P;;pYZu9c{R=^?g@_7t1u}q1_wmm)ZJ;*=kz)n6qiS<hp1q+wtb){N?`ETl){<p3H)mq@eHc#(HHMRM<vSwl+y>dP<Vc5H'
    'G@Rgb47w<UD7X_=xABY67_4~`Vn13Sy&k9AK-CODj2+ZMI$2CsLU|jSgvNxiZ@Ei8R@P{W6f99;(=2M<powfs|>X@E%y4()J'
    'V)J<wZu^eD4P}b3(8Bdql8#W{sv3XOqXjfbt$8fPX+y+Gad&{OTIfsS;0J3!?4rN&<d3W=!tW6)sW?6)$QmgYum6<%Q@RK(2'
    'iXrW+z`A71cy$@H1qzsWY}4nM?sVt3k1qY3reTLc^u9B@v4*Q%3P;5oc=QmKAm#E-H!e!Rc<*lOCW8-VFjvzhQkHMljar}D)'
    '-3pH-rvgQN2?jnQXR1o*Y$i3r;fNb+dHX9(fa{@7N9YN(tVr}n14nFG8su67FvxpS`xPOF>0v&N05p=W7{fVQ3Iww^otW0S|'
    'Pt<3dXfszDwvQb&y}5HmofL&yUtK#(#gg>?lBJ*tjsqb7{;NA7($}tn*sObh>G-GklI)`j-q2G*h*U*?NcT^JJEw2C=A7;QH'
    'ZA}N?ze7G{2A%B7I#D?7}lp%d~d%yuR0=e1bA56l56dy03&Zhps89=+p^@97N3>e(`hRdEWZJik6`!1{?nLg(*z~k{^mKeav'
    '$J_ZdhBhCINTUukpPaA4(L9%pId$+K!(&;4r-V9!3uCcB0Vx)HqCGE|8wd8?;ny&-8*aWL0#OYi-$H<KzwFDJUias3|NH5{Z'
    '4U;Np=Bfbjc=ee?UUZY-8S6Fo_Xb~7A$?6>%ot2_0!*trLQhc>xnMZ$DGYVLfm%n6LieN>)=X{g~AwAcTSC6#FHD^z#1S)zK'
    '4MvgjAKpyAjnLj9j-Sgy}(k2I%t5{Vv&}-??j*A}jb(EcKgltkXFW9Lq2d@*j$`KHRG~Ubi8u#pY$It0}K*iyM6WmK|FGepe'
    '-&AEYUxN8xjDyo^*LQ?j>_Of*Xtz@l1BqmIKFopE+e+}%L_OnCh07a_J6<e53^Fm4FZl#y!z;me$iYCP7Ah42*4x#E5j*Ra<'
    'ra&HULZL)$$@gvej+EjkHdvP13J1<U341vfBDkWX80D%^E~puWBHmsRqpN8g~2!)u5M~;0%=Tm3EkA|IuRJjo(@oRz`fgFr4'
    '#BW`b&y@bV|=fvJx#KUwL|g@dEh6x8UfO98SA7=%(|uDB%<CfxHhVMpC9UY4PKk75zN=`w{0cKW^x8t@N6Kyu58SAjV_tS;)'
    '86GbMO;S_ooH$Y?ag?gnJ_UZ+guY3#AZ2xoAo;0_;QK@Td{MiD<O*d-rCNR&>OiM9lbs#C@n)l2T@C~y2(l|ETNPzb$M)3QN'
    'cHLRzcoI`kOmb8bJoe_fYf>X>xxgOI#M#SpLofgzuAXt(+A+Viy*Oa^n=q|@Ia9cODO@b`iC_w7Pu|0HRa|7jQ9Ek0@Xc5bl'
    'LPkEC!wMBxFJM|(daV7-{|G^3d^8}n8q}gZkU|YkZWnSz2d~Pil)vt*y|qdMVW$_T6b>CVlUjv#J#<3^_bZV!Fy5wKuR^<bf'
    '{as`FUNZ<c^<ZGcB1^?H#~Yp7E<e$r{+JA<{$UH0}w+lSHm_=Wm!wy=o<TjmRwk_rVwsY_DY(Z1rMOeMNUIM6QMYnDEaIbF6'
    'k1CJBog8%;Z>Iv%t5IUA@#FaPNs}fHJUg^v3v<UH=U!r~d9<sxJFl(`OquS<KHKSZPTt37p`g3~aZb7f|ZP3oPO-3wi`60YK'
    '8qM|b-TQ7#KFfAf+xK2Bf6VR}JtQ)Y<xcXRVQ4E3!5c_(Q%bw4c&ANVjbA~0@>W1DY(xwbJ2a!2&*0(k0lmGZa48&Kw*x3xO'
    'a!whykc5H#bl>Ee&UUlii)OKMZb4k(js5sH%Aow9Hz>(lQ2>5n;u!rH^GRPuSMZuARWY;p!_2_hjMCGtmJ`x9gXMN)cz+QsP'
    'zcRF1?m?hR`K&`Uk2pfkqyu7;B;}wQ)_tbHRNBev5lj(=52vBT=?!_D9uS5UaX?f&pf9fRuJ7r>kPdm*LT8D?0bnX@a4SyrB'
    'v!Qg%Njh|H1bt;@j0StX~-o=HsgIu=0FO&591HIP^v7BwB`;ZLTOEan~3YeUS$jN0%_L*we$KgXkkB&3%9}FBq(dgx|T=Avd'
    '&k*g{WqEeq~G=*ZQ*AS3(SSUZ@KcPl&~h7{JkYeUZaG1jjx0uIW|5m9cj;xnva3?NRjvPC^p(N2`TOXEAZpxDr*lhdrtA)&E'
    ')JwN0Fh@6?LdHv877*pQo9TuzseceB)`YE3j3qOx5Ktm-mYqsz=RTOw@qI<I@2FanYa8+g>loh~nhAH)14tWU=Tyn3`3!kDW'
    '-T)3D?y&*mosPH=sQnj@Nwi6EhpUK)MqRb||-x^YD6D6!b6N4xgsU2!F7sI5&495t->s;DSO1EGNppE`g1vp7tHa!_MR*h<r'
    'bvrd|??IGoApLdysV!kAn;ccsKMtT`C){;zRAE77td{^YvHd1y2E3GkdB6TuU7?=2qpPEZkaP;qK#uZ$VL6==r*30~1vU>l^'
    '8kPC7#>Iu<%z^(nNL_c=rw?@7PBg>l32DeNS@URfMe21V(fG^Bd@mJ-)Tz`)1-^WiWR690#3Iky|a$^e5_a&U@%-}?F&x*Qf'
    'C2wUUEx&^(Z1)^`cao8Qx#(XGYZV&$(_KLn+Wng8H5mv^`ZU0(I$H0fp}QGhZ00B8D-Ugb*5wIXUmA<%DbruU!Oz+RrrP{Zj'
    'ly*L_BbCF0AXw+kJgDM33>m>^th_biHz0r}*nI7-SuWC1TJ?q1<wciAB!0YnS)_!DW9pgI@uD9s*<+a!~r{=$`6^e<bc)y&p'
    '_dXsEGXW%kd5?Q9SO(xh|sE{*CRgKdzPK6b}%#+o>)aN&8uUD}lbv7JNL1up0zZhwmDL9!?ekGcD3lwcsM&hdHY<y$%F&ZOq'
    'vot;e4~@tx-wh9%T=1KdfdBjEFF}QAn7gYE433Elvn09e8sLiI!TOfQoXL{ziC94+IdBn{xZSPw!<!L|i2Qn~6E7(a<G*gxk'
    '~I>Iw-}Vx>Z1~h*;6+unK~zkXyrMG@$k9UhQ7T@Zp<q1DpfKnCQIv_o=b^cer(X!mSLO_%Q>gzGL7TTW$8P_0f|}v9AB9HTR'
    'RBcS6S=p_|9n89n<7VIo3R&6f3o4ouR_%;7^qvSJEwvUXUv<x-;fVH9miqe|cLXW^|+#VHAWqfVUMUbO8dbKZqiCJQ_W~i^t'
    'MtkZ8#&&2BgmhL(3Q#8`e@s!XKyGCnwW+@TLg>SrS(#gBxYV=m%Q9G{fRbg(h|JNyZDq9-zcea_{cT_zd&ImMcnG<TGAWnu`'
    'e+a3~FKK&^wenh><b!V?{TnRJ7r3_r8%Wj0Vv64k_deFEBxG|C2IP9U?DagIJT$P+K@#}fcT;?^7i-2Jq(-N>7;)OtUENY6J'
    '!RIccrMU2fy#m1Eh(8_2e?Kp=Fngv>ofF_3>6=Y$GEx)9;GZNNd0Fe9zN!+_5N*ot29@>B9exH(wg|{~YK9%69C539bA{U*M'
    'M^>ahDqxb?LVpCk@(gYC*5e;1$KHLG8Zx!Jp~;bz4j{dKlMdvO_Ai8N72L>Fd0^mmF}tGhKS|`6d2S{DCflV*8dkD@vM_r%}'
    'GjuHZ}_%3dc!NRp@2ut#Y-sVCOMj)nN3!>DvWuGRUIM($|;U&&E}vqjSq4TFq=uqB3~4Vij}-MsJH-6)d@C&A;=#i-=QcYy)'
    'i6cLvt_JQ*83?(Hi(y02)ekE^MEKV}_)^mEzb?FU5Bs8VE`f<0C>o&&23;AQb=57v*!69$uj#G7_=;!8_}zY&^n_5SqqwdB;'
    '3qRGBb)DMJn59-6j^-b~b=rQN&{|xq{)0R2ELcAUU*uI?U7>Owjo)gH~%+rG_P4xjbiHe}$X?=m1i%R2_^epf$^?-sJ@)V}='
    'gltKXT?x`Tx*3)W`o=?ehQXKV_m#g!_z?TA)$h9-5xWNbP<Eyd(oCrjChy`-N@wp6^UOtoO_q7W8)S-S;PChVbsJj8QqZb<1'
    'v8LYV(U<S@8HV@<lY{cXR&kYKbEJL87^TIR#~+_TQ#Oi69W8WD{gOAHnL{Ib{o|!sB|TEAPHDJXx7B?FZgy7WLfCfZA0=Ol|'
    'BQS*@t*{&gW<i9+<dEKV$b8DO!zJ*44EC4Ck^GQN{H;8;Bb47?2M!x%L*lhyh?OnkU-AOph$NMa`ORH~O#1Y73K&VD8w@+vp'
    '|j-VJ|2zd=CzYaLD9BEa#zSw9tcSTNryPm7LZLa_~Q*om!AtN@BUh$vGzn>Ul*Hu&H>&onNKk|Xo|u!`b=2=s68jwenby;t$'
    '78I^~GY9jZT#fnQJwskf4G6Qa5rJv~usC>1|RvdD4Nb_gMx~3TSvO_KcsAOVOlTCRB9`ZKtf<-nBwxX|IL^_`y*C(dU|EBV<'
    'Qd)c1V`LQ5q1(z34bq4kCc{HosHCoh0?2na0A<5d$iPRjo2rksgV_JJs`j&U(Y$c|8cqssYK$Xk@_aQiG?@Ze=^ZaquD6Pvc'
    ';PZihQM=fp?z-r0)WqvhhS<3=gvR;^gYbPW9{lQZ^8%hUnm$^FRf6ul6b3dTJljGU70ML|ETxk{pTc}vDWf>wfag6bux8xQ>'
    'k|!QFiDB=c<R}b63wrXf`6YqJzgs6Ko*Eg}%iACE17%Zhr87avsGbx;7=5Up}gbXg+YN|DcsI|BMg%l1v<=^gk=13TSOj;RT'
    'k66<hb5bu}w3Hr_SqqwqDQU%$E^6>As*6@p2*^w0Jb@8*lp3t3sCBb(JwoqfOj(w%6`#pOc4^R?U^$NV=!@>VcZid#BFbA$='
    'l0o&t^yf}V&F__E05D>fl$Z8-JiDWXha?wQ6B8>ehxR0+y!wEU19%;FLB7hN!5QAm%I%!FqeBg2I#s-b1v<Sf!@G@UKf|=R~'
    '+kg{kLK;G7Ixa@ym9fEadeS+?`Y5@T?C6XwE%F0|Q#uH{9Jh^~cybzp3spGmf`f9k!PSO7fk94yKF>`RGA>CNb{Lr|r=my^='
    'g~A!v$!2&eOrpoUv~l?068+`A6JyknLn9_oHt?It4`aECrV^|(J2t8cbUrt?Z+HeKe*_iYVLxH3YWO=4pGjL5C&@S^rZ5LYL'
    'DMkx<!UmIqzbAGK_MTQSB!KLT4g<-0MEPp^a_`0%5>M167^*t$^?mEP9Reh;d?aZBYt?TkU?dxHMe(vpE0sdByTiUuil6cL8'
    '|G%YQ$iOTZuFwcQ@mlTtP|y{}c^SoyM5I-xmuJtCnu-002#MC26~_GUuY^D4cyjxQlleI{RSFGa)FpxxAB?xSHNV%PG;dq6c'
    '9vvB<7nt>#qW(2J?6ParxBmvjW-GXrIqRHC_C4Ee*W7wLwSkRjQiGyd2jzy>bJT_FRS|;_el=8-)<uw*-e_kX|P_Q3;SI)+w'
    'K252~k2d5dynNfFYJoTvZe0*~Dt~nqBQs!NPKF85GlwgHLrRBxHbbulXibzgSFDP6?q0nRI<}FFX{fZEi+T>Xl0|e=*M<)tJ'
    'pF#=Yo@54+Wr^>9hB&0)x`_~{drY<3Y;nwm&fZ?p8JCwIDvCTiC;%Idde5yjrs&ri%h!8H;hd169>2G;XS?Di0mq!VKeVVJb'
    '!pPz(l89M6@yr);oVzO>)$Y`%?5x`-ZDE5Y!K3B)!oi*QOt<=ga^y;hWZowgAo=_f|1M=M!uja`$E|Om}@cg9GJK8+-)P*Th'
    'A)@#;)5a;t#3GDu_v;#$I8=#FaFys-Yh#*>Zku&b?(fI|l>*vac2`#HKi9XshBA1|pwhK1ACL{>sAK{EVvd+62wCAs750`Xz'
    'F-j_||$y_HcxNeT}WAG&x_DBlPmxI*Zkd-bbEgNJi07n<(+E?RnFj4Kt_{b<AuRZ*b%@^hJ_+E(8+S4i3w|_8n@!06qO0Xn1'
    '5?V_)VE9qfM;i=hD#BcvzZzISB;F%hfMsy;Lf*cQZrY85&-W5Q{g$?6TUW{M1greZ`u{u{b5IPq)W%S=^p7XK#Wa>~YZhoH1'
    '_9r7t~uWx16F<Lzn-Tn38O7%c|JPoL#OYEVkaa;HuLVF2J)aMscC?znEJP9Rct@LY8^X$1q+|Mu1gmHIx_3LBc^#;S*d<D$?'
    'cp(s8225zih&cW%b0hK$)i)LVvdg1Fq{(vuz~5d4NGge@yE~U%z`+D5L<!gfH{{Lb4~d1g*%&c@0={@jrh~v(e3As7Vw2rnM'
    'ZTx!e|>tp`HdpcJ)cFsYUKD0=S+g2(=o=56z~5TNa8PV2nCGPIwjet%8$%dF_P*@UVC@aJdTGjj<e{9M6A?+`h_P%+lI>za0'
    '}81Js!mk&`Mv>E=SK3Y@^mKUz6e68T4RDK|H6le*X{@uKP7-~->UVQXN<O~3mg@AB?EoPe~F{K4%vHsIDsAJYYxZudAS>+VY'
    'N4k)(qMz316pc!ibLT$<lLV};JG{>byd!%pOZSq{xp+;ej3$tTZQbUpM^RAHy07D9(yG@A1C1g-uc)4>!%xA&d9>H^+fz0d5'
    'xRvPt=aVQ=70<Ic){r#6Df=hBKkxR7Hc-XGn{>DHIdC1PPg&`uZe#;nJG^)sZ8j|tH)~f9k!tWYB!F?>3Ts_AMG)&@2*I#e;'
    '}ecgU5wL!(JEoiiFGtdhq9+5peuV>9&*kfkrnq=OPH+4+2x9ZRFY~-AfsZHFrA!x^<ND&LyI;djF?dV(8kc1k=lTo))qWSSz'
    'Pyk!o|^QZFR*&P3+@7}AH0)tHv^F4H9KQX-GMb$$uf{KafmBruR(jT7hbu9};KFRc0F3P?&77$*8R`DC8I;Yg4DVZ?>DRFqq'
    'r)246<|1&+h+qXI2gbcBtA@#{8RBtsErCc8P7_b0O(Lwt@RV;Xr*?J<X;iyS)*YZ*1Mm(94X60QK)t${sdfLhMBvJg<1WQFu'
    '-dYAz&^W&!ZA8Zm?mm@`X+cg|cQCV?LoF4x;<I?jP%H&buZqjUn`i(Ny29G~Tf7RHP=&o-N6kXRAgA%zv`;m22SI91v>_++A'
    'qNIiAPsJy=!t_fkyb$HSV(HM1s7NgjA5Y|HMJ2vC-t1_UaG7fI$&6ix%W0yf)%umR1Ex5%62O+ab+p>HxsFkc*?2gz-;9_72'
    'QaPmg$^&xl+an77F9>=P=%RHa!!Fg5n^Gc%chh;5Q1$@tLj+X&I;0u~{R;EB`;=;Cxt-D#DQJa-w4Lg{DpjJ^b$L*0cX-W{('
    '5dFp|_U8FU(u!}Fga&&=biu$eP7Bjo;Vj<qR%Y_I7m)&Z1X>c{}Jvh#wJh5xBnKctL|j`YP4G9!oWTx`-5IF!fUIkAytSz!-'
    'tK-D%={!c=e<F)n&bDd(JdMfmKu=T#H$gB9m9=g1}$qp<a25Y%^$UjbEeKuUj5!ozd)S-3i^5*=|rCXMkm<HAR3<(4N_xaGp'
    '5lQ;6yst*c*Ou-Zogw%ZuG^P8clwoD9*-Y*o*T2%pah@e4<H2rs^-TIL>^(sPK^0;X+hf(@&jT>P#{k^aCHpwGFH!%OynFsq'
    '?MYTZ0#sC3dJEW^@M=lLg!9y(rPP3Vg(n4$7`(?3B7fMYuNtRY#CwVUj}L(cZ?|`tAAIiDZ%M1<AD6#(O(rJ;$9Fp<k8Ol)|'
    '8KnK>nsBm6SeHsV@M>LSjb>1`fl>9r*n21H9QHE3uq2XC6ctfj^L6LFiXrbpD~5TFyOqszsk+-oj=)^}q1r=t--wV&IX+=mG'
    'OJ+D1Q8)n~laKFlCPX-Bgm4<izivRRO-M%RpH3soI)r#14>Z(`$miE?{9-O=zsJA<k3COk4(ZsLSTH>832obW!$K)y+RRE4K'
    'QNbd&MWLu&XvE3r<>IrDAHOi(om$75KA);sK{mj;s%R~8ws21~vwu!5WmsCNWc(U%!<BabA_#~jwz_-$veh97aE}p%&QyOHW'
    '?h2lXp@?EtJOX881<ew{v^Z{n6^cr+9TL?^TpoMK+BJ^JWup0K+wVrGXfA~v@SX)@v1QQ8$glDS2W|>}DY-OYfWmp(y5}IHV'
    'NzU0p>|XLW3@~{hqm8L4CeKyW3s>^$uclQ^r(tJP=hz2Iudrt05}C}bJ;#`%y#uo8Pu#r!j#Dv_-SISqb-l?XX!?(x@`n=(q'
    '0#ZNLg8HX!zK}=$0o8@9)G$Fo`xrr3CQ?`^5~=@&vd(I80>mo=H{4hgYg#)KErazMGEaNXib?8JcN8Yz0TV%CI}v^eIwznM-'
    ';NW${^zV4S?icTIFzgb?X!4>q)unF}vw=2S8e10I>xC>n?{n9o27Wm=0+hh<zVN_naz;5z*_<oyH}2u=k(mCA|x8e-yPi1DR'
    '6V9(i5<^537b%7pWzZ4s@5s@P8tC@E9jL!4`kifZgdi}rLO}*3j3Te|ucbQ!)pHJ=3`<4+zOvSd7-a0v-NT7BcMVI#bV<ZZr'
    ')`ZV??oJv=GTU)8kQah{I1QB*87-Ytrks?0W$n~|Cvl|6NR)Z%EV*j;UxsbfA{c|q!(4yeC1&QIf*FW~w5GTabZZF!Tax0vA'
    '%~d5#|*4jkm5{Mlc@1H2Uy<1&eKSd@F%bEu{hFGF$7QmM^7yQH}9?+;aI_9M#YKw7*TJ5hbeUEZeU&VE{e%|nc<2|8~%als2'
    'wuEC_J)jq7&Y@_u3`Rn@^XaJbut4R&bgn{wAu;8-U3WGrKIfp9>>F8>a_vk~LQ&mJ9Jc3^F$l*Dmp+)o(uLBIfxcYwiH-E-#'
    '^F#**E!s79)*LTYf6tR^bn&N0e@HvzL2;fpaBdW5t&(DXhoI)yG(3=6}%6UH7yNBJ}y@Dj`>WQWv3I2w$#te9I_Oz&N}KZ()'
    'PeTNpVk8C?l{$$%ItPW*{uHb|&+Z<M3j22UdD{Z+am<WxpEN1MTd2cHRFc|QUTDkG4FXw7FdOm)>Sg@%H?d?ha-N9Z_Eb%p_'
    'o&qe279oeK%`@)!G}&Vj)KqM34C}J#6AEv9zybbG4bXw2mlCDLy+Bv(*_w6pfkS#|>iQmkbuB11$j?C7!eNC6qZ#mop~o8r+'
    '%>(5I3|Nke86%Q;9`+XyWYK<pOBv44t?=YFwG)dkd`#ImIBAVAw{O!`PNLSB~i4+4Y`vHzw>}sTJ@S#+uxA-mevMmTO~15lv'
    'T3wYH@=0yQ7=o^@H=nr^?8Y-`>Wf0I#D6&*)nBtnbq=)AX7~o;mh&hzA>yvUAqF6|cOKgaocpF1y&iIE1nsk=#mKxmO`CwBZ'
    'btzKo7lODjNJoo3pQeI&)1V5k|e_L=95^t1aet9IwZ#KPjCBh`&Qt^IOo`gcUCT&0`otX%KI^c7TrE{8WC{^(WILZyc|#Jzt'
    'eF>-}cG5Q(^j*ik&=Sa~3Up@ZE4wgmoIJ)$8eCAJP%Er48!?6KPX`K(yc~2Ay4A-|g7NO+U;reXDEG2{Sm?^S1jlh?(LEYZG'
    '$T^vY)=tFhhvrHcs)`^~WNU1IpylTi2$_eA^?eFm*$6)Tc^?63IgW_?tukPZy%@LiT`mcO+>qZ@4Hg%k-I37vXr1G8-ny{Xf'
    'b6GS_cxTv!&1$-V!vaw0n;=LNFUrYM@4s);Exseg^VMRyFdCBBrXpXA{EMv#sPCU->#|$#@l!pPdA;&isJ_*sCKShgcT>`)|'
    '<s5$h*jt<pcy&!njyywN1~D`c)~0fBH2v`{+A12vlci^XncWz%Shs+~ZLaW+~t)7K~5vX;M2-eD(eI7m(4_DNCQn^sn-#G|7'
    '_=h}cW>-N(Z(;UtnTCZW?UZLiQ}-Ak!OyxLX;NZakv2s#h@5Ssn(JX2Qb)ql>q!6^p->0zY%hvMx~lR=()rGh*M?f&%A+gm%'
    'jDMb)?p@Q09xzE3vPw6%el~9xz8ofA``&-!qdp@W(L^PB-C)c&;Y1`w9zpvBFxu#}%CeyM)iYTC&3-5yy0?W4T8u5BpBc9J~'
    'r{SO6EY;&3DOQ>B4g6<|`vU}*LPuPEcbKi37r)*vB;e39MPiQEW+ZA|CuG7D4@GurbVNf>|GlKZ_sX$P;6nJCQxZ5mtzA|7Y'
    'b-MDR@y6xt(fNfE>P;xuY1be=p(<EU?w0!>*TE}w0eIw91R0ag#YV_#ij?i-Y^Gh@g>IB+zKV%kgZd2D|Rd5fppb|FWvXx+V'
    'BFsNzeG9V$@)7U~5&m0!&=dy=SbQ=&cCMBhf6{Qf7+^zUFM=qeuG3%$KBT&fG_31w=|;^fA5NBnv$R!!XFWz!JN~ZiAW3I#g'
    '_tD-X10h!JE4ZSF4SpiF8@0ONI1&McB_aO{@5=t08`M5IN8;xl^K^jJ*Xgm>b9xb!aawNY*uH~4DA25{Uok;P@;nLtp+hcv*'
    'edG|SAKe-#Eabh05i=@gmpp2qjwx@{dN~XDVpD|CYb^a0i?|Ku>F{TwV7Ls=F->*Ez*V^T2Ak`+`<|=)o+x_jTE`g;!VNXda'
    'R)t0WVn>dV9jvksHAU&j*=e-HM8SlyWPnh*a5GK_>L~pIUebgVf03OGO&dv9dzKbmEEQ2eSZ2G6F>+?UxZJzOgy?EPdVj;o('
    '@BuMXeMbtdDPd99dgeG$dMA>1kLB8vmNVS*5V$P`pLC0jOLSX7<tK~b*C9yP?b866@LBRa9=OQti;nv#N7+GWYsLsr!SnEZw'
    '3{6$%B2H*mO@BasE0KT3G7rVkb0mWU??UEr^fjVhW$IIK2|Q88?kY?{5~j@k>2==ji2$omlT-mK9;6tIq~QqA*V_vI(lSQfN'
    '<dAUCg1$x&mjcOI8nE68AgqS;m>G3k?~hh6BlS#8x&s-Kh+XV?C}5>0A27r~O3+uUHx11Y8*XKpc%4(BzcBQxnwbLt)3I7(w'
    'IoIWnf-HfCdp4xN)WqTHM5ai)`?*&l%wC8!q_CpFj7vwpB<PM3k9uJ`+v*-Z7Z*pm6*GB=gS=+15W%^(SqqdRS=FL=LYy^c}'
    'vpcc48_O(nCRuG(>5UMs9C6Z>-Iy;(>IZFO1OVWDlbwAx6^#RtSzc@aBM0ga<M-H!L1fDDy48Kx`}9sT;b&w5a*Y^FU!6<yr'
    'xPqB(ydal@p{L+Np0IIT#v5V?7)AAt(JhjRC~jAb~VXqY_^!c;PFt#Zq9&NXi4?_W3N)GplX2=-LfH62_3_sEHCe82GtyEg>'
    'eNNNRWZTq^uoy_>D6=$5>*MI1)^dM{-Be8_<Y7L>Sq6I6HQFn}g77Fh7TMqa{sF`Bpe<>-YY?YH#jMC-_kmvFyl1Z~T?x?ko'
    'H~)OZ)Ez2PHOz;Eopa+k3|2FI$D{_`AlLxbLue72wRc1*oS(6d7LH*%O)+A4YfBr8h2Bm_NABA}-Do><L@oG8pU9#T<DItnZ'
    'SUQ{9Ho{9oU+%R&;$HE;GzeSQ(aBw$(@{^lom~1xNj6xoiBFZztJ`RJH0&{>(2DdzrGHWEfncAz_U4p&xnXaah0PBYzEH6@j'
    '0C|u_d7%C3EPV|_1FXc?9EYvipH$|i4q+pjagg`zoAq~%HwQ9-F0Uv~5`MRU2-aZx@r-;wjU486FpdcDHFLNd_hz%SsNTrD1'
    'FCn&{$=+s`rNb4|DrHu(j=bH(~S!I!<O~u_n<L4@RvTf29KDn&V_e1l`!(jL?w*qlY3qf9fwf1;4j4r#1@@>Vj{6^cY#>hxy'
    '$xQ!K&F%P0mOMT{kfA%#60P`g<ia{@Lsq^Ztez37q8xD9M3C$1lDKu^RohM-IEZ0L2dbANX(IfJdkj!d!uKtS<Pe#w*;2sP*'
    '?Z8J(l!J{H21ayYQ!zkT%(+M-{p_`}Ryx1r#&wCvx>%S9eN^lrSJgA#9|1{w0U16NW5?`hLBn_@CJK(~^JZeHqFRlm!g!9S;'
    'psT;jnUc1bes%m>@wR#9?Fo~SZTyR*R7!;)>L+L&M6FrSxP&pqh0zf(Oc^Cjaqiv#5k!QUIqrm60lJALX_y)Ru2F)vBHu&t7'
    'I7*w<ibx3i21pRN?TE?CCC9oZAK17Ul&U^xWQ5V6XB*X;l{L|l>1BPNZ~t~7TcSuwnUb<6oUy@-!!g?iIRlL9km;)?iIAHM;'
    '%8v+SvLLt;g@2R2=7I~Ge^*m57MyQ-O^y|ypZe`U-dnyvJ0Y6R`VVg!w9Z4m?|8xlYSo?g*693`N>06^+{n545|Hz*jqW(Fn'
    'rnOBbyH01$D|f0H_!RXiU|Q%KjwNW6$u&87n2@iqe|m1lgKa-v5)qTe~<?4SjXUm+CZxxoZ#?4I-?)JixJ?BWq=-v}$9^_Gr'
    ');Fvo}!Nfy4qIydOwOm;68?2nFLp<k&rQ*Hd+=N-rK%y86{3raO|K9fI`zC@VKcll$}C3Jc*kELyC?47eXF+ZIV=fHVqAl`~'
    '*=^X@X3s=Z&!3ACf7kqk`lVKkbu%ina9PE-%vHO0x$TTN7aGm-8lc``h7QL0C>wHg*uYlI;MnBe)-6uWpB9r=mju`ug@n~Tz'
    'qP=Ixr|wjgQ}0?NQHllT4kN1LDv#Lf&FBa??(Q0|e0XCv!$yktRfMFVp=%plXv)NB)(RzfjG<N!j;Ui^Qxv|G%|xe%t1|Bvg'
    '&NPYQHC5_{ChKvoA~;DLDg`F)0J5aY8SkIbIlpo4<R1XB-XR>YC`U2%<U*&+9KuB$Cu^$QyQdw^M67W5D}8gf$P<YlrLizu|'
    'omF{5v~!(vdDnrka47nP{4(r(?@li4&+6LP}7rS$XH3SIjK5PO)v|cn)ZbjpuaO>&q@(y_N%)wH;r5w)HfQqY1D{khLWeqEs'
    'IN67QNij=Yw_;9p>4r1SebJT{t$9A&fS&IgA8neTl86}jT@WDE9XD@Lm0z<z%b8AByerOC}(SiDHSQE6Sf4AHATL0J+tw}4|'
    '^Fz^f~WgY9R?4#2$rM{3i=owoUj#L)0iHLXa1Z3L|iyRmXTU|IQv^pjdkJALfC3u&<;Ro*L!zs(^k)g!FL6v@x80!8YkSXJM'
    'Uy;35>^_38{r8tr*{7?!1@={4=gc?lAxMalHWxq!t<d~dKX!*I$D3bkj71wM7~`|7LHPQss<OCGL}OX#T3Cp3NJzT6FPQ1u('
    'CTPFgESXg*41=OZ_2bkf4m?6!2VkMg_tGpMX{^Ho43zvR^>f|Jq=XM&OTsKR>#WB+UH5yYK<xPEy1gW?e3g{w)lQW0c2c(j8'
    'w7wCe<13H6=L6rcaY&t#YNEd7KPp)KUe8BW%QLt?z`T;NAFouK|u6xWUPJ^7D-~cCNc=^rC7g7s&F)xaCL<$_h~wOwJ-48OK'
    'rHLIIN2&-h#v=ewFp#332)h52>Rgn;zW50#5M-0!U`V5lQBt{n_chx9b|*!fd25Ar8zp-W}a)*TjM^)jBxR&7zP;^ZS-{j(^'
    'vmVMX!#If187l1p0CavAp*?%p`)LjU<cFVfL?TO4RH#Fg&>|DT?tsrv_@T$B3EdXAbcju<-UB$O=9B<kCp<E)7kg7jyp@!rs'
    'JVq`F4G_7A)<%F-ID5O2{hPI5NKg#2Yf;-A{K+R!_7uSBx(myhy7GXVD>2*hSzDf<4)OYxEOeWaX?K5y8{(|}18=)0eTaipw'
    'G7?51^}8VvLE_BhrH6XsdjnsgPAklcoCdA+W6~1;?dD{DwE+7QjLIK^ER$nnuI+CtsKzEqOzhf-{UF_guTB3WM5$w2l$R|HS'
    '7E^h9ibD)YQGfcJ`cXb)nKgb4V->dP6_5#(K=&53%PhLd3J!Rlgysrd}6T!sfp2n&kYNF4TL(xZy{1lP{(1PY!e0P)Ox{kj2'
    'CkHFq?W#{U_I@7ygAzM>o%<Ay}n=+_=Oz+mg$6;pB|#BxMe$5dA}@7SNH2&hQJ>}@v{hml^!$2e3)o4|DQws>INf<B>Z{;B<'
    'C;Jq%2w+pra;s6BxL8;0qa@p4-VWH@SVaD_f-<SLw(j_9#CG>4w$6V#(48cFAxm8p7RzWDZ8rWh?7~j~Y&GVLP%#TGPe)TkF'
    'm`r!;fuKJ`O2ht^drn#qij)%^XYG8kBmKP0F)8xQ5el<&u)QT__^rH4ihdH@>hq65(@yrxeft4Nz%@U=JH{?>-ABykC-OEE8'
    'vXE?-nHdg7j-Cs5NDvn?(`b(7DOQy^$IisiW*XNzir5-GehzFzVQfJ@M9X(lP(>l7|$?LcJgV%jVNfyQ}8+h&C{WY`Y3ffH~'
    'MTn5aPct+w=SAJ~G%7Rg^653}mEV|G1vIR^tLy3~3_+?%(frqYzDzDI#`G3g8gnwDHTkqCThhUXml7vOJ#@<*f`)m3``IT>o'
    'i1>2MXWdctCpK;Bo8?AP6izEV0bc7X!4?m4(|Q00aiA@$mDEn<w7^}%&o6>5_tsKc(^he8yVU@&1W=eO6{#PXdZ)$lqt&A1f'
    'EKT=oi(gwX51SVRKZ8?)0-2mHZRTk^vtuXFj%Otm>+dgRVt1+tazt9y?8k`PSrpgh(`-``N@6q^cwM!-X8Z%YaAmv-0q&rqS'
    'h~`{S;~%3Uy4<-E>%wl_d1maQF(lWZm*N$R`U!27!K(_TL4biPr?sJ-!qthpU_L5bnQYEjf}3D{d10^pTX@{t>t2JIs|tQgi'
    'OE<?Xp7SS=YMCJb4`q5v-pga@V6G?eHAT%`|&+aT(>i&bdsR7MCKR&7_vF%F$l%=0ah_NK*$AH1ZUVET1Y>x_<SG@sCOcJ3R'
    '<VQDD(2<d&lhD4q}YDPW5Erd0DLJvp@r#4o0ul+&Y=eHcuHmtPW<%vC6UkEhS^2_h}6p$2rVpF|;F;)Ohb{Vd95vZcLa{Ksi'
    'eFIGWvz#)={yyMJ9Jp=3_(Nz`w+hK(w<U4=GE-O}U)oga!<&6@lhqaq2mU_0>@maB;81P<Oe%W(aNJ|*%}L_lzi`$Kt@%Ia0'
    'r=`q1xqW$x`ad%t)cnpvZ=jcgYJBNCr3h9`U^q5AyZGRkC@u>-3_{gMTQM^HnB;g2pq@=D`8Pj5j`1>&tGDhWZgDEu@vH`{n'
    ')-40qzoc_}I^b4I;|<e%+($zoqmjVI>u`*$n}{xqOz`2|K+CbqNCZiX70*LENQ3C_P#>KYg8o-M=w%2frClgCLp9*hRZ{YE0'
    '2x#9o}3WXJ9BlRGpTS4Ljp_utl$*w;k}Q`*aUD|Hp;lApmd*}9#&eoUWy2_InhcHuH~Ig=qL^Ck3YA$1GW{*&l4w^?AFhV9t'
    'eg%6Phxe_j9P0OmgOd5F`^GPs4A5dV-ZIZyAVQsZ%6BEY+}?n@QvtWMG6D9687Rs-lH`1pU#1yjcg-Ca9jL$s%6BvQT_NkG2'
    'q6jnML725^Huao6nHzM~8q+&j0DquPBXrKq#gc4u@+j`hX6eT-8P<ayf>xb{1F`t#s=VkSN^5g}Y2o&*k{dH-sIzKGxOl3Q6'
    'jZCjxFz^9+>I!`c;1wZo-cBp_x;r}IT^N1>sdR$AT{XSU5O1m9p`G`;-x!3N}!SRh-^VMOAY#~*C`QP;z?SYL9*FS13$11pL'
    'Z^kqed2x0$=(_VcYzHmV4XD$I=qZNh*$c%A6D0J-r4YSY>5N#y=0IuvggIMf^-cKs;s+O}UnJTIx+PbeM4o~QSV*X%z*jW{6'
    'c^{JmnvecpX;2ttGdd60%fIDM{ISum=oWli?<8TQT1Vq#N(_&7by;qD6T6mfo&^|m7ntIC$haZK4y+ru%y^O0ZFxr=tQs$U('
    'L##a>}xlq8NWm^6-)Of5O26>G#ClbhwkXZ;XXRh05y}$9g16v~?{Gu2(DVgI%VMtQVx55uR-*oaqM{i+(y<(#R#l`lqQHypb'
    'PKBe5grqXK#XX{Gji_*V*j;Poi`f*&0GzZ^>&ZWIu8!*uBIexaI|{Q_(KwIw#CM<6b2HH)!+U_e#0N@^gQ`V^zE`oiFfikMv'
    'rpS=;wL4=;IGb2OBXdXy4A}B%)@<>-Gi!WaA@U3=>)-sB4Hsr|d^Q_ab!3HI5=`uX)QSB8EC;*^o<Nm%mH$0#kllZR3$(PIT'
    '2tZh7))a;|*awa2xe`eeM{7Qs%_sBqpIG46rTiP-!#9{za#UN3s4ismX_@)&BLnjP%8s_E_Ph^$RlsxE!woE~YjUmDm11rSX'
    'A!VGqRrqpOM#9z@2H7ilBj%t<-&om6!vhbrp(rDmK}t4CBiQ?0L-LHsu}qk;KGqOMv4~4lwvkf*M`WnJ#7pPh$@m7@>j1|CA'
    'p->rs$f!*&Z-FO^}#U-pm7QgC<`sH`sFLgi;nL_yz9xC06dRfe=t=u8#;!<ieFqW@zIF2@eiWQD)Tb9o>&x<E28;kY^?-f7o'
    'B7s)K;Ns0xC%?BEiU`_%PB5v-l#Vf$!@onXp7O?*u#2iWmS7$5q))JqNeu_oJ=`c7u;@OK!izG}<Gpx~h?k|bN!Z34%QkH{o'
    'Ui5(JD!~7Wj%wS<bjnX%vKJd}rfi+0x?t4Ks+u`Lfpp}%u2^!GrGSWUW$Ee?l3O)MBe&$U_y=5t!h4h0Ym~LQ$i91_VK1`|v'
    'rSo)sLV^3%g{wB#lhO$qu;F+O$WpQaM+RR;T+p8tn)5tN4#~<{`VMe`I{2v>Ah(2tYKTuQb|xY(b@#xRoSj}?Af4h&<*xUe|'
    'AJF@ebuAT25&Xus<NrfFlbFuPU&(1HrVh4MkHo!)E+x>Cll)bH~h18@z@UGYhNhJA^Y%%DVGx-Qr`3?Cw!GP8~HTyC_Uh#X$'
    '#iw$+oEwti$=(>AsnAwZ0DBWXL7K%#L>~?MwM&G>@A&szWv8pw1oDB*b6+IgzBY|2_@;k${$NnvDcDU?^?APD<dD|Eoj-A2;'
    '+IxkzDGzqA=&(VdWY*)inWoPZ%zQDA-%#5E|-!^nzy-Yo-6JLlZFj!5-7jpB)$SS^qQfJ<IC2r_bcYDkil)^jOg`Q@$S49a1'
    'kltFUl04GNJAnH(YH{zXqbn&wW^Jqkz=6+#;)~G`;>*~Uue1)U`E6rxl0*_<|?hw90_@35kCPmw+On(jl_T_F3RrbtE4dS&i'
    'Zm1q@uo);*vTxulJZg}lI?e+aOWd!qSb#qqGEB1)%#fCK{%2qC4IT`3iOucs0e^5FtdV@~QYRE~|GnmkWwcChrMMFp7g~*G{'
    'LZZkf~KgV&BvJoj&rr<*^4R->6og8ge62*ci<|B`hXS!6Y7nMBS0x4>Ry2x$SA{jhgya_ijuWR4zO^nF2NW#qOk30gs|7JP='
    'Zplvx^7P+<e#C;;?7K?MRf?jfcrnNEHZ`Wa(KB=;3Er-%wwm9#*O2ypq+^QD%DVb|-?iY4UeflJQ1Nxf7<CT!!pd6^P9}L}O'
    '!ab!Yl<f!%whl;?$J1xVh~8BE{w@qSE0I|ivNcp@p67p0XUCkYZUe0R!wgrSc`03iR)H%71>Q*i<fC8)SFf9;)oGZP?UqlBb'
    'X)2Mso<p6hqVl}}61>q{o(p0fBvSap^?{pOF;7YSjqj5%z?U*$<J#9d+x-^q^Q0?SK$rCg^U{?ZmUNmQlKc{v!a1wg#QfkB-'
    'BrZH}T&pijGhWL?CB|N_YpxxE%Xe#-IYMmQlMCZ*biIwZ&Vxu$mz1WB&kHEC<4#5&cdcEIu5v*FL)CO`1c4vmiJG@~iKP5r#'
    'K2UPfSfiJAu_=yQRh32BM$nw_9n^_q{%7ZW2H3h*r1MkX-NjNPcHznj@6BX@m*<LjL*~ZzI7Kq40&ELv~JF49C*G9v0w9cq>'
    '!G~7DJOIFFKRsrWPtPw!pq2!hBH*$Fg{K5gfPI?FG>f2c9PUVKQaTHC4&g;Y_$*+h~bN5&ylU*Fr$yUAxa73{^|eOl0gAdcF'
    'JirPg~c4SGK7AQ8LF*^M(h0f2)PqXKKt80j|L&qE-|`RBEdG<!&1vvC&X)7nX)Z6zkN!dvlMjd2@|yibX=X0SnDWSaO+G)8H'
    '*mcFWWLKD1;fV4tW=1lnnD$!G6nKH+$W}o3THWK7t*pnLO6Qhf+<)pNi;?$qym~kqP4>z7z+p?Orepo<_P<9IcEd#`|W*kKi'
    'M_-|_)PC0`;pPFUa>fLSXNI1G`xjLIIB92~0K(nC;ZtpDYxLWrM+3m-Wpl8w5|VD*hsAd2|9gX#Tm4Os{@>_pqanN$lA(?Bf'
    '8^f_9Ppdy&O8I~vn2{0+uTUnCOjg0pFC@ZZ8sFAV%zve$&jn7xN?XPY@U09{?^+-3dir$dE6U@p8a-vp5IDc_YHQ)<*IlFLp'
    'zc`bs5GW*xLw6Z(izHOqDayB5Dr<BrnEHuh4n(;v^10B{cb)ZK~ZA-9p&(++)yVM)b)El?)H$x#i{(16;}u;~i!g87iWSauJ'
    'o};;i%340y>X#hJoJ=f_qmKCz`o$Y_GTc0m01%1-%`#rUZVCum1tW?c?gQ@0yL%bU!axP_+)VMXd)8}_OObJN%$Rf)1yGEr@'
    'MP3bOAUy+6Nu5k8CjpKY7tkpZN=Pbi;!vdCa6CJ0_%W51ucHbw&<_y#*{a|~Q1k189*6#XP<#kFNK(Cn%-bey0ok~Q8>R)4l'
    'Y#^2!KsMo(<O&IXqGsBKZg@VS;W0nK3m3`m$~=r1E_RdN_x?bYBh>ae+oW0pJ1=~jAS}W=XVjLW<C`t1$CRNYio>;z;y!4(v'
    '9x;M>_bzx0GBVm-P{CcR6K?Xgi5=rXtY6wO`PqdCIJTRf~s4*gVD<!%_=SI*}yY2?Agd=n{6wh_Q_(ma3}F)%l0d*nI7}Pv5'
    'a*KmK{Wv<}R{_E24|uqyo9JBcon$$~2#h5sm&<b57l2W3u$JDv5|$)g9cA5Nc6bplpf0ZM^^GD)X046%DG1oal$kfE*yHbZ%'
    'Jb?$jv3n(~q6a9+Y7Umw!XiL)316J9Nc|KY?eHJ;3vX3-I2Y_ZAHFD_EddZK9JIF<2)SjFO)Qu0A+K<^sZ-Aadmgc_jz7DZm'
    '+HVq?ekzRp0kvtwC8j!T&$iR&X6`&Vi;2iTzR2C=|>ZHy|%rnKb+%g3QOKCa?&YJHCIT))cIs$SKm7@^KlJ?~)d;S|*3*DsO'
    '@Tj7WXVNa9BE_pSUfJyWmER}(IMxmqiNYtzKEqH$27lpG@LcQe>ZU&Yle={=1~IAr5dJ3HerrAlH}=k{y9L!E&eJFJ*k0BS-'
    'JB~O85tdsy#n^%{|iLLd5zQU++?aYS{sG}>CELze^THM5ca4*texXskXhW^G*@XYg#7-oAA|eKhc(e?5`0Sz-#0+h#qV&DHH'
    '$0l8Ulx{)fRy~;LwkXJ;EVDp8V{H7k1shZ5-bN(o+Bp03zJsS2i`zxiHFTfNenwbBa}@Az6UYh!GwJt~I`bMJZPA8A2;w2lv'
    'ZwPzBaO3uVG;(xQcKm~&_sxVkVJC`D)>ttS7%cMUjhRC>?|v6uLXK3gU9vvD7Fan0cJ6s+l%M1yP`&DRh>1kZmoS=7u<f=ZU'
    '&i-bv}nu;;@b-vzQK(1^tU9T(t3M$*#=}gT+gf?ONaU6g0c<w0GpJS%uNbFnZlTm?tk5h3NqFAQ_Sv&JG9+3I}5?n9R`TeWV'
    'y{$PS`pL~>#o(aW>?IG?IMGN6wQ1sCt#Vwdb}$K*mQI3%nz#og9s#-VC4-eUHn4}=ZwuKbp8=&h^IRbq>Mkt+xCIVUWu$c76'
    'BWue9@#UrB6qEF#M;&?Ap0i|h`4vG;*y_?E7!)OCrW({x*e3q(2~fo@n%R9lFkaCSkI~#et2~tPy=tBKh<eOiIcQeL+mpA$i'
    'Hku)I+IuwmD6YNM(5p?ejDeLcRN1y9=t%DM@yg_`@ux<+!L_W{yrrYQo8l6X=<4Gn|N<A)g1kXbV*ZCJA*#YJINAT9@yudVN'
    'e*8h!B*+|++TgHta(aq^kyTs@SV57*a=-xdbmiT)KN*X2=f5|1QJ?*O#)hRijotrc*gloGgCR=(L3RKjRsjRX(?F?>S}UQho'
    '$`>^$5P=16;<y^^>WrXNX7n86p)_l4v)oY?NWH&JeZ`>VhBQ`Ed??81*w6LVYPgHTMzK!e^z{D<ENN7E$W(O6(nN{%8u1vIL'
    's7o)<Avr3GGhbz<`IvDb5ux|<=j`a`+DPAzZnb~EX33jSVyomQ9ghcfahq$sFK0yQcH_78lvc-X2k`if#;?C(I{Rya<0r>0c'
    '^kSeV)X+vv7B&>W@HJ&Xz-F*1|!E7sKYx5tG8ajb^<_3?Ja6;mO2whKbLYzKCE4<ODTE0qm;*#PAZ8Zg+cY7z(J{JVj|nTkj'
    'vG0@YB^wAp0<`bY<Ew!%HevjCfCuK+kuJ5>yH3!hpM7l*DI%&2=I8V%@GYa5V3&GUKM)f%Z`5pXx`6@7d*9Hlrc0(7>ZH8GP'
    'M=M#a56>@5O6wAnK<et`ghBTC**mu#AYakG&<dBmplVH~yWaBXE+svK*FE)Ji%Q_gRs#nxA+jjv{pI5h`8cVD78Rr%C*9dzL'
    'nx*SaQfZBm=C%PqdUUj6q<6G<W>?wB5F^)}!n4SK_^qq&M|Dqp37m2l^^vaE2<7xv$_njWwdJ`g}uFwupMkV#|sx!`v^*rTl'
    'jnH}yfHEBr2XbpI*Xs;dhbwSZ_wj=K&t!-wDe-|{`A_aetKeJXOqFIQfn?E1gX;Fe_rqH8^X7Rwh@W*Oj9=;FgY&8^9N_Vd{'
    'gN@Zm;cB4iIr->t6Ir!tSx<fBzO5697+5ROJn~qL<~y29cb1qW4vYi>>#SQbylOS{NqzPUKRvsEGUx5ux(_|&g`%(DUhl~FN'
    '$_MEaNZ;9Fm{pDL9?Ygqq(xrHD!vL~F81Q{lR*BCOm?)uaO&*%=kg`J~@|6t?@ZV0FI?q}WgfVz|;@Ge0W7Ja=~phwYA8)K;'
    'k#XDKt-;M6nMd!FuAuN;3tD{`53XIXLW()E2|w_fcL()kT6yNEs_d_^1Lq%)@O18pm^O&T=aEn6Vp;ChuLbwS!FkX#Y+q5)n'
    ';QzC_4c_uKAY#ggB#O33)<}{z9;X4t+PT6#YqP+I@h<6_6QDLz~USaika*-7X{P5spUIAUc&-%+@eV6nT5C2@@<N4DnLqDT('
    'uG3GWA_@JU3BznNi;p;222XP&K$eih83U7Hg~G75-GeNEG=9y_kH>ieNF=tmE8W*K&<vFXixb`awLp>fTQ8`}F^Ha&_N9bVh'
    'WYm@>)GbC-WM#ky~MFqaBv}odRpN@jQ3MS!#G&<|AXdvi*cW?0|uZ1<bC(Yl=ld-Q@q7>UG5Ln$gn|gsldbx(vL~O5zqDm`$'
    '`2mjo0@z7wb3q{Fp!V^mr8R`E)ys_one8{<Eb!1^J%9*C7YpTa+*t?t17c^^}auVUXo5){~8p-*sG24dXP-m9^4@F@NQps;O'
    'nw7(y=c&x&txW_gVY1wa!7VAtsHsj|xo71nc2wEsShS<Dth2;Gg$WTFA`r>8Afvc<doN3zb4m!={x7W*D|DSdv8$h6q2s$jj'
    'UE~N8fOsr|zC`}!5uQB_EzCbsQK_m<W;yiQ8p3e>+96YJ6H}`|M3Oj`Zcuv*HhisAC2-@Uoz=cS&oiHlvETAcTiX?3tI`brC'
    '8ST{-cFNEguunHbFqWr6o|qgh3YnFn-k7G=7!O3{jMm@mqsO0uEzu}N$}#Qs)ATv;W^ZegTWj0`+a}!o7;9dVs(zXURF<V#K'
    '9C7wMC0g+Yt7mPWgHY$(4m=$$x<Nyz>_o(4COe9L@vH^j2p`&ykZM&9!Ojw^3)w^TkVbUD75TS%pyW#H36O+TIS+1mgQ5ogq'
    'Jc4lCL<vU0Zs@!TLF|rF`3G)MMLwOl3ssQnW!>z^tt3^HERn4Vyphx?EzcL1jUU`6(0`KnmL|GuFabpqZLgi6y&~5&h-V3pt'
    '*+wBX^bN*{wDJL6UmXKND_eKx83{aBQ|tEuH^IczF$ENM+l2MlUaL~ATfZcOUdaLLfWn}_mEo|ai=d4(Kqv%-T@c#2OuX3Gr'
    'Mp@Y2mZM})5?vwQLHAZy%Cf=23d6#>AK>xwdt>-!;O(jl;lB5%0=#GdeAU_i*XvKY-=M`owuiQccQVT!Ve)f_@@018SZWFuN'
    'pOm96bopUs(#gCNO!G;V820f@@*dqZv-N+7{zJpFFzsFg?a{w?&8bx_(9^x@<R+dQU2=DL%&n1S4cO{RscPRPN;Pj#H9;;h3'
    'ICL``d)dY5n^`?F++3X=UoAUk)95p!|FWfxDR+Nkz8EMs^}4$CCZDiyVjrXjNUp(Z4?cH<m)DPfVn|2ro{svfwMC5Y)e{FNq'
    'x1Dq|cI*rb((elxH)S4>&GF-L8l@#`@Gw;GE2inDn=w6m$7!az{y%OwWJd`{ySs;@f?PYU2x>*?l?(7Z_z``Hj^Fk_gw)tAw'
    '|KWJnv6{hLQL0$e*cG;k^LM=gtoe{aKK1yz{zUUSK}ymS34Zc(}w3jfOfF^T+gbo~!1^6qYS{Upvk)2Tc22ALRTuwZ5Vu<`q'
    'k3xk@?Lc81%w((_zLE^Tn6_P}JRmBxW!2M=YIkZi_t*jrTJ;6xITo}Df?j{iY_w473H92+VX5Rg0o$WSIK>SU<4_<c-(J_4B'
    'aXcyfw*S&rk&7l>N!r<o#)|IjJJijBRz<v-ZaUm7T&z<NSHIXphB$-vx(x+5mC5(SiX&{0=H9q2G9HX}vX)bT924-pl#_rY>'
    'zrVpD^s#OM^kP;Jr^;13SM*Z=JGjhMMo1TnlnK7EJrDk0c50ySiv2J+o5oN^jg-`5|#WyMIr`wBez3x$x%vyH8Kd65?Qr1c5'
    'Sv96$e8wIo?x9M5<7zm9hZW|9D+8dWM!k-C>$xw?$=ZnID8rPSw3&<#$8no*ihvF&wRF>XId%NW%)*s|zpPx~rR*+kB+Jc?J'
    'qp-gy2qFcAOw2_<Qe6%@C!?l;zY3>D%y5`{h_tvR)BmT91v$<x{|p0BLhGMYTYFr(Q-qB=?GE>UanQl<)g^#G_(rJz>gE|Dg'
    '3%hDsNLB_r;&~z&@w}(SVl7;kfuCq|!P)U8+!wx~u3y}Mx(`ZblsW%uV&CS{s>knrmboZ8@@_=Q?Hk0vfmV13<G)a?CW%lXV'
    '06ctQnhzXc!>YI5AYktGcfj85G`fe(BKw*z!BM^EK#|f4DNW<ads4+T$}BwN@i~rdqkl#1<$8x~I-bvvCm`k6d|EQ4nDt9X+'
    'N(t2$}W;s5~ejLyJ~^52=fsbx6*m`;@FDuh?YYV4%zLsNOhh^gp$6n$f%ey8UsjU@E7uu5V>UVxAz%Z>gC7r=6cB2OUVwymw'
    'S35bz2;q;t?T?LBJIpndngGZ}1H*$c+R{i>Ru34mUNtpMN1%2QGMQG#tRM(bK2bfz&itrwAT9d?{R=l(x-Z$_n>ZVUaELrCT'
    'Dnv=uBCD&P<VHEh`AG7cMF|A1<(NVcfp+ylC0qbo_Z1x2OF2-lpP$rtkfJ;2MWH$37APj#>0obJ|Zu}`A&Zn0<8le@b+y^QT'
    'Y00l{2kpiq!(k>ru3Z~w{ne~<Z<ca&qk-jV2p;X~{ZpN1@fom-gbOk*udPp9PWYQEiPyW4Q0hn|846feRBS@wqq9c))K4->a'
    '-~!5E$1Aee`bR#d2bWFB%P)8!o2Io9KZx&N7zyXN{0J0I=|v<pdCA*e7=%RykpV0ehO5ve!3&wT54KCQ`QA+z+Tk|mcEh&<i'
    'SFpYvxEe|zNh61BXH@u@0%%-OnP5Z%++JQr7)q3ftcDru<$2gx6-MrrZwpXmWmJbo$sc?IE(LugUoR0{fCGr0K?AQ50NgWtx'
    '^9492DOOa2G>zsqI^GT@JTo>+S;Y#`kIgt@PKPl40-WIv?U^J(cYe2K5ANcH%bCaIk}#c;|qegO-b14@ZoW9W_USgLh5gavH'
    'n&7P{NLd21j6=&Id@@ChNL2(rTQu6i&=AkOBJuHEEc%iBvCA!#jqE=xsBB=Zz<VfW7lGJ-cFT_GTGZ<W|hC~uDNgQ*^9P<rN'
    'mQ3+t2K;pN;^{<ObD*F`p^(Pu{>d*v&sg92pkE+3?g063cRZ|ZF9a|SJu&+z{)`E$YB?x(iXEdXt)`SyO;2go4B`m^is&E4L'
    'QV6rJ_N*7}MNrjpgP=QVI!lgOTnC<nOe=vPLj8k&ORD{XKW94sWe~clfN}+N2HSr<l8p%YF{lSwb6^=!l<B2Nmcd_}k|HduS'
    '7DTxkL`nb#75e@FYkaZFJ(B>-QW#vD=IlYM?vS;!2Rd*($_CB%3Xk;l1{V6SS&_nsYcY+aQ(;m*pg}ub=2(Ye+RIIz1AFkPC'
    'HzLNw~HkHM8}m=30eW_MOzfW7Gg{gDWXTaG(0+HnHM6e!M5Sb)A`IVyq1y5LsSTsjbUimG$^aPW)Or<5(ZFEXon&D?7cJwfd'
    '*0V}FAcJoqtRM@0;xb^<$b8m^4O=@AT!KtdA}fUZPD0#LyLRu{oZauG^;ZVZ4lwcqQ%F(=aHmg!nFUIQ;g;YWx7h<b(JtKKi'
    'jaHu3E{u#rpFBEOR8CDfXnJZaL_kAfkkQh)InUj)XUamc4Ng>dvG+a#oSP^y|=nzqp3HtjPk83DC$HvTWX~fM=icj6*D-fSZ'
    'vV@jqWWE9^E|k)uyA)iqx!<bE1#xC+pPODBAI|QTE=DHK@(0<>)#OF)MlI6_J6bVUQ!HlhRn`0DUR2g|iV9N^7X8I~7IE6E@'
    'I%G20VlLvn;!umY-&qNJJFXx>xSUZFZ_XCcfv&Db*JIagXf70gacs%(deL&l+mFft%oUuYQ3zT5-|{4onzy&kvIvoU4Bl@9V'
    'u9JVnxv~MYYrzO2o&^Pn}pr9Tkp0N*aLwHR;NV<}gHS?ms*;R&bO_Dzo*|lic?}ZLb}Z0rKv*ILCEQ2~^@jvnjRY`i()dXo4'
    'xR2Q8}FQ}hfB{t__ROnI$leM((wdL!q2f>qx=&I#MbUF@>u!j$Z@L}-X8-G>NyIpiCjKx&2bfP~#c?PL>9dSCJEs*yA*z6;N'
    '^j<i!RRB{JGWI@IbOVDBz|DvXP%fBw?O|GfTw=RyLcT$%h+ph6v=(tRr5IQ3lAMz+WPyQJ>(Y$tL8;1m@A3iFTHV_Mhp1CrP'
    'j9y<$B_CIKiglpt!GK#<%`Vak>fA+8M_2qnYiNL{(-xyXOuFdoH0)Vbab;#!8kH&%I%CDN$9C^~M)}Y1TWNJ8sc}XMDJnyI<'
    'CR@IEhvk!Q`hAhgbCP4;yM*z2QGV9RFUL=Tt2!3shNlpfa(KjE%T~5VShu(@d+{0a-5b6<%l86^~Jzj2%n}Xw?iWW=T!3KJ('
    'LXNlm(TY_gpi}Vs>z+#rV6YJ76RZ`6Pr?rV(d&|EFRWC%}UKAp=bW5X50Hp&UOSjqyf7&AD!AVD9$f7vnJBreeR7%gw5RvAV'
    '-d5lwIm%t6_jn)t1?ap8_L5Rk8)d3tDQu5LGUkMI5I2R>;gC`_3%X3@2lRg99mqBxVD3&3Xq@d=;YejN<qA=BC&<~czo)DY0'
    'nsIz)til?hETT7;GqL`>Xq+um*d*9UktvA{=iE|N<dpWeXY>d|Bpa~xqzzQ0$r?lbSYpAEo6R!zim7@~-_$VX7PT}Izl$v;-'
    '_NtpKE+otC^DG<nKoNgurGbz~B|Du47Hw^3eX=2(q#o}YXk;s!YGYV(#SRmXfbo`Y@eEt;;hmQ=8pA4*rHHHV^cu{}g{_3Qq'
    '(I$Ydv(+op(`xq>)xP!@KYX(#xev~I9!|Y^)sIvF0u3BKI5Q{cX%YIg&(E6`Qdr&bJC}QlAgk(`(`qlF$Y5EPcJ<1j+M7Sk!'
    '*cki!dz#L?~WOni6j?Q2;`!pGE7CGa9&MuQ%C`#DHK)TM&|n@q@TjDMn1i!0jG{+@mQ!p)_3ug_G6hb+ViM)tJO<uCHd-!7|'
    'uCgHgs=BKQ5ce!4r%H?u3&aB?Pgx=j!eA0}9Nc0ev1>ch9EV7aL7_y@&wlq8By1!tT->OvET7)Wp5YrXeJ#5{ts^zX*cvP@I'
    '}5frWXkK$OLUVZ9Y$n|eQycCG>ZlAZ^T$9?K3OoYXZrJ=w@}YX*l)pYL2}$6-$aLP9SgY#$0zz3cJBn!V%#!nM0tCsET>mDl'
    'fo@17{y7MSV<#oppu3MHFnz*2Pz#37?vxw-d<A@v6&!^#n*p$BU>Uf=ONtN;RwlsxJH4?h>!-x2?(^LH^`Mi(Yj=?yX|64?`'
    'b&+&ZJW)*3+?#yfot{DIsMmXKggkR;0@x=Lf!WNf=8_ls86vhZ*OQz4}ReDuA9rOfAyR`!K!ZO*H+L%5-9hU7C!;55tRvy9|'
    'Pj<ypd)JxCogg@HOq0<EWmH*LSX83Ad31n(zjqlvFgN%RTFsc2|5&mD9N6LPUWhX_w$XB*0Z)ZiImrR)PLUfxpaPQ@I#J?bd'
    'G9kj=gN)_OGOrm{c*1Lb1;iwcX|q+UQ<7mCFICB3~>$3q383InBTX_~*g8dVgglL!_mVsT<urzl6TkRGYhPjlw@eZb1h!sIX'
    'jozAWd#Fth0=?Tyb<O+8G;H=*ard+N!7h@Fgo=^j@L!(;|^dB?szZXU)-D9-$4iE){fCDQ6pN7~=ysq`YelsC|I1kq6KzxR6'
    'W>7plmrE>-!%6IAXsbEFjOtWz`Ni-eJ}i*YX4plOAdKJ$7yppuMw%E7e@o^lydt{=V4gPXb}2M(#TCF7jV_G-5ri5OULQbw?'
    'gP;6FI%Y@!>gewL1o<J)Tbe!9=3lLu`IJ8*1)jvVEW5qx{-M;o4jExv`VLcLNAekR1bS58wqpKh?vFc`myPBYm!B!&DXEly`'
    '#iAf)P$}xL?RV3Q?pVFd}&QRxGT->~{D1g0grsV(y<}1P&~J#FM{aGf{&j=@YqN{&DIr{B@;-OL!T4+^uh0Wt=0~*glpp0|R'
    'a{RyxDTh8p6+I)F`uNDm*<(q5yv>tTY}5rDi({4Pi{ChpU-EsV>ZJ&{lo4AAA1kV)9+Wb6<Ft<<KtbodvKbt&qR`~w*+aRpC'
    '^ng=r|j>wggd?jM@b{<%mRfa>bw|qjp0%e<!c|Ly3pTeubx0fNOjC=GoP`&GyNXq8&H4t~EQ^#xQb!J89QovP*II=}J=TQ3l'
    '3(|pv$t@Lrg3b6;F|QMg)`zxI+c+=?&sd1IBj=vr{7(7kh3wbGD){K@e)eSe7Xe-kB$c#CMcJ2VqUEi#vInI4n8Tc`E};ABk'
    '8Q09t?c@($4#>ex7bXucu<M@avmqw?KE6n-Uw>e$WDRjLVkD@3+A}W1&ZHrSqz#<?_rYrG%35Q(eIC-!yi*%+*ItK7-9|>TF'
    '#qMz*hcG)g3>Jc-s<mY<<k<SBum~^Cr<DEOSL3c3)<sn957sd2Pde23u<#e^V6bL5$}Id0TxfVu*r))7}kmcZWp~eCM6q{>l'
    'RelW5dS5%NY)dfeexm}3j($y{43(%F?A9dDvm8Y33%oXJCLovn&z%J!p$s6h48dJo)H+!6&`$yZ7I<k#d0RUl<Ke?kND_1$i'
    '%@N_(~$w55<LW?Bq3ZQASm;rtr#p*MfnIcM-4(%6&$cWeLo{DJqr~mUIi=vPe=n7IfT4}s9|Ka-~N4<A{v*>_^$g47KJ22o2'
    'llLd0hu+E{gXVZof=RSfooluQQOWFg-}I*1l2Ll4dl@~iRp59t4u|mHNqyqZCs8$L0y<ciBtlGt1A_V~VHupM&%uJ_*9#8F5'
    'Xy(|=7U7ngsFl;l0cSxNQzHd8;Lffr{Q!y?lP!40zIn?!=89!Wr15(z@~(|F>HREU~8NOnuPxAcmbvnSZ1j7a*UxbvtqcLx5'
    '^eP*Q!3j#=O23+Hc#v_1hC6MYn@o{h~S%`GF{bz0*x7dkri;86PrwCTJBQ)ISNRE#iS744~VNURZ_xB|{2(Y&d*hiM@Zb(%m'
    '9($GSHT-_Pq$5UjH)0b$kS3}nf#BIQarHSUNrI8ZwL@A^4?EEd%w<REba<c|I9A~i3Sy?@k>`xfaZb5-9c{3KY|z-&@5*pD@'
    '|{IB_@<B20o+oIPsx2bhgv<m(g@-)$f#xdqeyLfQK4B$;v8_fW6b1E+?b8^z3eWc(>ufWnMGZCJ#;7{>nur-z5(r`I0Wpa@('
    'x=W>m@kBDK8y~%&o)Z<O=~c92(!7Q6L$W?NR2zSlNvwI_lxOH<y^YYLOHz$xul|*&qE)K(&Be#9_@HT29n4|wTA~YnkG}_95'
    'c$n|gr24*0iD#@+!MI(gfY{9mur4!;(9a=$W>rvT{D_W5s>HefCbU+F1VTVEn(yQ0lAalZvf_T+p^p=>Me~VXAoe(-96;?sa'
    'x&FbMpl3nZnb8t=YVUx5W&q*)e{L$YH66g*gLV*GjFe4RK3QdXoi4iJbsen-brF!5#(0V!n{UHY`+?{I2X-R+6Lzu@HeE&zs'
    '6grIU4RDJ(7rT2CH`CXvE7J2?GmsQjoSi3n8ILN0VFw0?*}GS>+royggTF>UtVZPN!C!In4R<SL8JgRM_nhcyDy+Qn5E)3GG'
    'Uxk}pg0gj`f13_?4q)Y)k#-OE0(%nBtvKEdj=DGbXLwE-Uq<>hCeLQDopi*q5;pxw=^lP{V)Uau|=>fTbm_)JrLhJbmA}<F('
    'GpcTIi*{^u!3Dy)i_(5K<v14<MkK&Ti?=7PsfYL=Qx3$pAb<MZ%8sR3YR#%+Hw*yc%kA1uR$93!>z=Kxyp0*5C*reY2NZXHV'
    'yv>}ZRA#BggS6efa72mlI;X@$ipB>OCA6GDf?zmPaCpO+)Jigv5e(I1N{rMM7%=_uLXwmh_tk!t68ppT%Ty_+r(xXs$v@_K='
    '-mK((qc4p4Z;Zw`GgXMR`JC4-+_dx|1WKMhLR9aB)LA(G4FOy0$YQG#rTF*2j-a8V>!;-hV7Ja5fO#8~c767J`y{ac7v0b#j'
    'eN>kb<`o@pC0MZgI7Sw7B*>e_WqzpT6HquzT95nNcb9KsTEwmSESJF-w@X658|%UAn~>X+ute2-h>ESN!|HovKh1l|LMDBfQ'
    '|@SgsQmrj+Gm)g>&yZ?zPxFZmY&2SlMBM;>WXuKS+Cv5CN|89&cVfxj}oq*h7`7#Bp6jXV!A+uZjL3AN&Zc}NNJrx^w-dS4z'
    '@v?02$|We_aVjhdxOHkKPI-QSEU@4DoH*Avm=W!JFq7)XGIw}Af<RltQ_5~liniH(n@B=t&1Vwsc@}|z{*M%G&~eRNeUP;<T'
    '6ztuFO}-@hS^FU5K4S-*1$7;m9HjTp6lNu>FL7D<BTDHG!dG4D9v<rJJ4&kEDXiEVNsCP<~Z$cQqbb5Thdyc%pcy`@SymUOM'
    'n>Hfl*jCNX3Bj8RZbyqP{-zH0I1+McsSpV*rcWh-o+i+?p<qC`OSg{dyqxiiUoHYZfy4h+6$l#qZfy-a3{%SnNG8fT0PGqmq'
    '@HlTt~IJ_PMT{<`a+lH%gthAY$8qvt9zgLhz7k>O)i%1#&A8#2T2YG6bHAO4-SAL>-w#>Ful1l$?s-oOQfiF%4nd`X$sSrkl'
    'hHIU?J_|NNr`li-=9_U>7B*KW<xV+N+WQoQ{@B+xUFRc(C0ozoMUHdE2vWu&LDk+EaKf$D)9265arM{$om4F?D9AXB#N$COL'
    'dfK77c4@6Y5h!~;p~;NjbwsM!eg&ZlHWh6CNPs@(B@h5Tvb-W7TOWSSgI^qhVjRUY8CgXYt&Bf=sF!{xwEZjh5ykr+-^R#U>'
    '(&i~zr$p4saZp>H{i`xJb-|^Do|k(dyyX<nE&$lhDOhgD4~$w5g4=jz|cY(EicH<nWTTh$kg+CLnU1^PdB%FGthtc(<_>G<Q'
    'dSFUiSDT90(8ngd|>ojF^MSFX<2Y%094Nm(Iri>AoeB<e~s~RygZ>P-Bj#s(6=Pfs~I!jQPq65`t|i16)_E>Ya#eu29278Q7'
    '8+P%|G+>WlvG{_t?_P5>>;3ozeyzc3H9t`B=~&&<Iwo`V2yaZq*$yKe1c!9GkzzVtVH3EA#fPd$DHdKtXsq7wx_FSrvpo>@_'
    '68(iNfE174217K;7ph>Anh(wT$x=&#y68maChaWTth@bdu+R9<H#7)HL&TD-mn^aM!p-_}H8P?LA(u_{#yI8wW^E5=mZ9oY0'
    'fK(%HIm`ph6{QjPZgATrAp_h~%n9Tnb0p&T-wN0Y^d$&%rnel0iqk&8<!eXLNc%{ko9zrE^%Kv@!x8kBrK2o$P17U}p{La&G'
    'u}2*cY81q(GS7E9ue)gVbZd|+(20;YxtG171Ou=PfuqJnjb}AS4;xU-2K|Kz>VjgH2nDUB~E?)71BGq(4s~(f9W!dkPYdsD$'
    'nyHsPQRAVbDPf*1*W`tdZf<2A}DTt5>&G!)7J*XpO|1fQ#Fn`72R$-2jxE4fI|ekeQnN#>l*-B|iZC2tV3t2db?A8=#5QI+@'
    '>jOkdAnrU4OeTlMGXLhPPb5Alfk$+uscQoTKN`P%1s1H&qI*%3gOI=+6e4m0!)uu>x<p8J@^MkETr6w)UUeti0UaLHkWXMcN'
    'a;pTh*9bnY55Xaj;E;0Sb82iRcCHMm2^;61>Ew+kDaPS3a_JAsB`eZgtDeY;~c><ggfePw@ZG42-7CCQ+B2;=2Swm+=a1M#|'
    'x%uH!v|+=N1DII-^35`x8c_ugCC>6M<z?(Rqd*8SW5c~Q9r*lTkJyDYX#K;F<9kDF5^P3LuRzta4yYL?MYTZOI!MT&8>CeYW'
    'nOs{rU@xiKnnvdA_{Q`J`cA=lbFX(F&AD9<%R-`6MNu06`XC(i#OWEr{9)qXDsp}U3ggOHTCNLf4~*_r_6-VbMcKwzrhth=4'
    '{&5i@MXqb&wrJ;6^6xgB6HEa|IwQ(&lI9r+1kcS?Pm;R3uYJ>T<_Vry196N=N(uW8IJo7KgDudec@SYYai53ZmAflsJU?moV'
    '=HfZuq(fjiK6mIFa<Uuh;x!sFBv7D>nq;Y^&W7agaf&MK}<Xt-Y~T>oT+VIeCFmBDdI3o+@kp@}xv#0!KO<22gPQJf6jrfci'
    '945oTA`*+90m?}zCegX!*?A&^|cO=3wd&{07kFIF(-{YCpFGVR|9eEIw12!5rQ}Pg^SmY16B6`Pv?7G+@T6qe@<($Ve%;g~4'
    '3RX?kiu5Wt_LE@fL5CgNc&VkKC7}^_nLq4?z?VIGdnajo%bW(kJywIwbQoxoMy5EjiqE9EvG5f0NqOFK*JaY=&2M%=<RuHAy'
    '<u`=5CY0KrHjUKqMACjs5i+PG*8=agD+>}oV2|v_X5niz$sV#nJJ0?+Jon;lr&~iA`l(b(XPiDsGK9l<cI(RN%;>+TN1%zWE'
    '&yJn%VeP&<|h1jhoB=rH=RVZrMuh>AB5i)!!DCr<#~XH1k}UT+&v>z+^;e>r?r^*@7tRaR{oIvNDYc8KZDJ?qOFJqxo3*)0k'
    '#Ink@jS!rR!vqlDYWP_wAi&CNGfYfWa<w`r@l{e0UbHTDvD)2V6J-lachw_O8yNb^PQvhecospus+^89g7RTydfFMhT58Gw^'
    'yUU7@dcdH&s7{Szx|6}nx^eN)>-0yB=Uc^YV6>5a%giZRp))2`hXaVYN=2niUF-2<)o~v{B$e2+$8d8ESLPMC1CkF3sHlLkZ'
    'MrH1XXYG`8Su+^2=og>b0V3K$q<uwfLiN>U)*ngc60XM^@0gyBZ7${>2S*^e(v!a7M`PC_5&!|n+)`W;pTRP5DU8VDolq=X7'
    '!TlHTQ|%`=}lSY7Tfb;#w}36;c%78jv*)J?a`0Vh*++O^N^L%<cM8yx1w&jM-DhYvp|lihyWr87ROx{UJ-o^MJ&wRpR9u58n'
    'iF9{$<z8bNsBJ!`svoP5}xs!@G0OD3d(Jiywz<94~f7)(kOODc8n(@~YU6*}YC+(w5wr7pZ9%HmOIRIkaU&{=X#dG>{_Ir8?'
    '4COK=k3bszdOaepV{Ms}WRKulI3wk*x@Ql7=QgFk7DRSjJ;=%G2_Yh5_!+DTyaB*RtqU8z9w#Cvu&l)jaE8tH_{9G5YQ8e27'
    'GW9dRBFZm*OB83^+-tHYyZY8OV>;&*Pby-~HT560aed{ify&ZZf4e|5l$u(c00bWrT@9M-*b}@ueCwyCKr}zV-{63a4-D>EF'
    'Jyx)YO4je8Dg{V#yqi$qMF*;Nf~bBNM-{&xReo`I3cdeToOwr<jR<?bTWSBaNb-}SGUPI}xOM&P(ij5t#gzi^oY<B|HYrue!'
    'C+Q$m`^?gB}sr2qjx453-s`fV=5<Rk%P<AsLpmEP5Z@u#2m?YP?RGym#fivG2X?YoOtfn_~cpV74(OCFQkJcK=AAZz%0hm@p'
    'E-=)4+|aQn5~7w)8X@BLA?iYmb@H>1$J%jC_WYQ|{mtJUPq3Bxz5a&Lt^I^A5_9Z8(QL^Hz!#msUwbM~X(u5xYO?W?T{QU;D'
    'NGVk3yrrO{hGu5Tu2E~Bu`23A4Qrruh4ep$rC#+*ha5Qy!7PklEpd)fLrhV6s{{s3l7$(x3<QjLke2pUiVu6{geJYF(-bPb^'
    'lh9=tgrg1!5+JG7E!YtNiZa8P4URvV_sj6uXyKw_E)624ID;F=Icm9`p#C`ZpEGA=p&4r&WemSG>Qvf$UiYi;xx{i%slkeau'
    'B(9=dw-z<#T_?#_!}J|r5W>Kplh*U9R<+KcIlqa-cXMxfM5o<GF46Vxdq;QBxWg%(`%jnX&QQV2uCB_bwUU_lh-%hyjN*)gA'
    '$ps0fU=Oy@ar!uB4qKge!m&QvG!wPzOhenQQ#RCQcXk<z8FuL-8ka^;-7vW_DlkRTDFX^m$r4RrL3LT_TP<=7W#eQ!B4y1zx'
    'ICvv?MSih!V$?^<#fuR2cieQrCJU$n6tE_+%}(a70p)-o()Lezgi6(GuwxycY`Wy@teh<ZM8lZ+U@H_RgKc&OtqJ+ewzxdH?'
    'nao<L}#41L008k><)P4Pf;x0_nRf@xoYEU%cQo772`xX7@n4gDG$1rySrK6^ZZymhyop#4xXCT!v9#f~#KrD45b8oE>BY@|X'
    '<c&61DZs@{u^q&rbr}srBQKS-m^H<Dpu?fvnnWJ=g$Ve0nXjWfY;&HO)D)Z{ixddh%R|SK_Fe%M!$C)`ZBKewF)&1xM+QS~`'
    'bdanO%F)YziW_mikzXC{tUyLE9J_Jji4Wj}SJSc^GC2uL9S`j;HHSqQSrYBdJhP5n+;Q8DriT=NqMfy5jdApi1F(L?DW9gs6'
    'leiFcozttH=3!w1gMM$yC1eLEqPZW?1>dj&Iw4}ErpsqmagUh=Qh!qm@_EPAAkDfye5vQJ(@_!Ee3ytVLCqVY$Br$VpbpGV9'
    'Y7A^esY-wNWD4I{UI!zBbKm;082ClRw1s?yU$};V&#_Tn+syykQV$V^okd-hYR<kNR>C%;``Cx>a&uY2y#y!QPxoBl`&OE0a'
    '!wr$%`z^7XB|^*kjqNv^v>*O|^hE8Kuvh^>o2{WUBreVw~3sEkEThDsgq=*c!@{lG%Yy^hk~2Xy!;u6^+AVYK2m5b35=(taJ'
    'v4)`ZZ$NT-@L-Q;e#9)UD5{a_%+;c%8mc2UYTewiiN`h5)9)v3$XXfxvqK>85C6<Eg8Coyy1D{Mz+NBkOz?OxIxE^h&R46Hc'
    '?84PxwF_0Agfv#5;oCJ#Z5r$H(Ti3H;v-;ZYgg?%nLA(OJ?HZtzd}+>3n>=k=<qNwo>@&8vi5c<r8V`QOX!;AdQB5gEnV{;f'
    'Nn>V>{1lYTI?3jSvJCu_(>*uq`f6s3%O49JO5qO<041c1~1`{)PbidOkK}H+{qA6F4ue=9A>@_x4z-6Ardv+Ph-4OcqNsWRQ'
    'Y-b3^%L7ANZ%l8orgnZmRF*$HCx%R<$TC3qh^l76UxUY*4v~Ls@T<uVQ*bDl>&z3d9oiTceNT+U*P5-iOYJHw})R&n%QA6f}'
    'a8;pP|~9rJ5{w-2@Y!i{gEg<c2@O42c#A`--oOlfi}?wm^dz^Byb*vk6kEsBbtkCXlnuXo3!gN%mZ_ziqo1lt=idov%36vF1'
    ';qkI!ynGR$smH(SG0B$1X5}aoqdCD;jI)c%hBjfq80TpyS-sB`(=8W2QsovncdjtilW3P%mvH)u!Lv^Guu_?+uo$4aKHDS9|'
    'fx>u=UGK!fd=ucutPzO@ny~7OI|^UH%UKPQB}YHLCsYl3B(Xfu1bg9GL|ov1|3TsqO=ji*mS^6xfF8E#!<0N)etAQ$hjLyWS'
    'a2X?t{o<K?s)|EgK$xSP&>aaXKLBqa5Qp`uJ#buRJ%wE#4g-t8>s2Qn*Dl+$5g{e*Fd`glgfHli;T%PMYt7M&E^V(?hZoKkO'
    '<dhPVK<@3NFughQqe2?A3i$d^6BM{v4)}lEX;lc6VsGBqh)THYnLuqNR?sZex0s@-PJMW6{n5D^CP=WQ5m>Lv_1v7W5A92U0'
    'LTgYp}rHA1+O%>16F24a@Z4mwEa8EtiSVDFQ@-vS5`xi*_$0{d(-7!`vU<aB}x^X+2+D72-sX$IzAU$Yo>u0({cS8vz&`c7z'
    '@7ymSh#TsOqD!{S~0cr?8$frW+6P(B$h5n!jNwgCiA9K%r(g@__2`6)PE>g`WWw91jMhOvParHM=SfDS;-#*J~(0jJClnTO1'
    'h!vu7DBTy}Ys&~Bd4`(Zh*1|rN||`O#j))02|Eo)0E+1;v(;$`L9@I}74?TNS3B39-$eQ6?DtA;?5uxxQHA7eoAeMq`<p73X'
    'u#Fm#B-^5et0)5*0(}yrzGN)qAO<LrhIx?kAII;18k;TZzG|mW(>hI#x}8p*>=+Osd3~|ZzW~z&IL0$i{sJU85>45hA4k+eA'
    'rOT3enU8LQSj7-I4Ho=R&OAQYR|jUWM$JymfDqBz1QZiD`!+Gg<u}Y$6+Q(K|i%l6RmY?sHnNpwKkC?})wKV$jQULGnSMPZH'
    '$$*+GDuhPG*qYbhJLHQyJ8@qT+g9KyrsSmL_4Fd`#FsoEWw)@iKyN=nOW#oevX9UBAJn$Uj>n?#%Q!suTbJ^Qy`$+VEcIuJt'
    'wQ%v0KHnEZ#E`iy=atb~2Rv#oq&)Boc>Adr5%4~>JYPcU`9<;f{4nv>T*QbiwRJKj`P!({8bl$9h#VpbzHvNYNbprT~Z`E*Q'
    'rsNOX#b}fD@i0xRK+Fnr&=T^SNz#haX(^-zI(VzRUobr#d0u)0CvaTU?UZ4*2mSiUSdE5{Vz&1OBOcBpVn2Wo=-x-9`%+;W_'
    '*5C^jx>71P{a--^_d<F`%u-C1fDz>QNYi|L^0}s=`P*BJ*I7Y*YfJ@ub*{4L1v3$)#qY2MdxIMi=l7RzF)aD2>fPbrF+>$0$'
    'JM-hzE)g?_QOGe{9LT##Jd!=!#Y?%NY<otG%D<;BR;+Ua&`nit9;jY9Fx<2GHqrwYJ%yxV<TI?+Fs9aABTrjI^d;W+VRhgjo'
    'DVCKT@YO3UnB_g7f1X&`nxnhY8b^(S&d+}7tNkW)m`OA;RbL$d)RT$vRHG!Yz(Fq+^E!QMAP3Ze8oRNU)3H*d+zx-3{<m=Ge'
    'f&8Qg&;sw1|pckyZ6*^g%e%=~R-3<~Kq+@hNth;Rv5|5xnS9#{@N`HIjvhem5GY=+Ie2C0G7ga}I09$^yjjfOCSg1o^!yFcA'
    'JI&7t;hphfgZ{LmDR&WwrYzjv;dJLoc8@|O#~j?``h3W}{A4>sDRSWmSzT<T>1B&TF!j-SGNsHJ&i=wpd-@qg%{Iflz|)IYK'
    '{0oPHW(+VfW`QHQ7;G4TRW_Nx$b1{Zp0&mAH8nMo?LT>_!Tfo!#x`mvGfkD+SSb;-DD=ny0=$B=vrYnhzMO$D#--GI|tz`RB'
    '$?8SmdVtD>e9&k`ksm8$BA82B9=v{N>7waof@i#rvS{DT?}vVGFIe?rMod)PM)6<;1gpmI#+o@P1LN(ggTjfIm}VH=%cGSxu'
    '$Rw$f()9)(_a&2)uXaLFZ<%d!6keDG&CEu0t5p09DoRhSD__H}<g4=Dpn0O}G?MV!G4@AP1UJzaS6vL$)&K9O2Q;mNNNOD_E'
    'uc@Jgw;`6?z&|5q!Dy@<m6U3^i>u}o_P6HjDJLnborg?Ig2Fh0pKz6Df2OdgjATw4CdZZYM%(2$g(GIBa(<n`5d$-VF^rZRU'
    'N4ewPj#kC){ALJwN)C50Aug~PE32Malj}CjH0clemMmu@KHYeTy~QXeyb(*}2EG<3JRn1nrWQ0V?8}57z%P;g2vds_0*?})h'
    'erQ8j`OHNF&dmBqeQ4I_;q2OL;v|{eRv>~wC_XF2CBTeL3nq)CQi|K3Bk|_Ra4a*jIT1fpL8FX43|Pmdzlbg+2c!~Lm&yGC?'
    'yIps<4!rbvp4(kMw12h7LvxDWX3&V}g)LR{B&lpF%*5CRPj6T!KEILDB4N)TRD6{^@8p-36hNEmCpI2YU*we?UkMdz5f1!k!'
    'NS$y~7MQkzs*J|rJ!IiO-X55aB)&QAtcSQ~~Fa13r-Y9bP>0LjiDk}uWsYJV!b?>X{+2&nhd7}*nZ?K=)B>GoqDq{F?1>~OR'
    'bI{-)XxQz+DdkY&~jS{mcdF~UNj6HG(k7LI5c&M(Ri+0`s*!${J@idfh95LA7I{Qs<zvy9-Mt&1%N!XmCaRO5eB1tl7IPx}Q'
    'mvhxTFU@IvVk)pJLXi}6Lkai1Ay%T#sA#8@m-7;H5}lk8?21z6-kOX_D(LD$fr^*Rm}=yrp}tqBbz%WuTF;DSKl**M+{hU;;'
    'S{>eVZhBR`!fVU={r2Eg~*KX+FMOW%~xV)WtOa62mDs!)*4UQ>ZakRXBtn}34tE~aOFs`>c&tJ8q3mLj+~#Rn7?*!>S;*S-s'
    '{Ei5v5Q5;uy9hF7t#Zk%l;hR-nzgz#daq1LAHQQ<qaw^``3wVJ^W#)mCl?5t(Ke>)K8d#mck2d86i@cskI964lazZIg?_NMq'
    '%`%YP@)4&k5`13n?qT{wnqaCl_Ateb3%fI=GFDjdy(ie%d98EQ5Br(N?CnCr&RV&=1d5aYfoXG#5F0e$9}`*}4`KL$l(rWFM'
    'x)bY?K@S+9la;HM?_Ns2ZoqR)e-BI=myr=?4r>ED74@TLy0%^GQ2%;!H{z!%D1?jdX#(p9o4ZRWrvH{{V3kr%3#x_{r2qGW}'
    'k`DKv&bDB@M#I#Esh!s*D8Pka9n^GFH#2ySh5;b+mT=ZnQD^64WGbQKJ#s@7X1eu9F3$DwqdX_<0NlSalkX)s$z!0A07sPIX'
    '}G}hZR4Az+O(B>nDZfj9n{|gx_iZRNly++PUEbu$CHXnB0g2Y@J#5MQxDPtVq;DuhlWkso0A2%_o3q}6s1ZsXeuePkb|w1e-'
    '7ZW_Bv)8_BdfS{{F3uG7X;!OkJ<uBKf35M)_7F6_dAqGTLp8h~w^ULG&m%OA*3<`9T|jBxzqp7Y-XP&g*;qHlw9dYKZLnVkP'
    'Ir{(*80#=X%>OAkRf(;soaT>6D&x45XjuGc!M%-d>VmhewGUeiA3h{iIMq{=5+%&YEWDXkR??afefV0qLl%GZpm2AcK};YRQ'
    'OnHAw_@fEU|)`#XahOt)a@;5dKVC>|HAo2(&Jj0UVT*AW50r4NnFJqUkj5QANzG7u^`xL^GER<UgNj4b><Hz1p&wqc2UwSgv'
    'G={#~vof=$)ZQvT`yk~8#c<%n%cIr)Z?SIZGDr?%>VNrA-y|8{putdNpG_Ql=5}{HBU6bjtWz!;p+ERCK?zAqMv(a453>-wm'
    'GzPNtZ;h;`IxBu`E^D?P~0db<QtIVQZxJU)%jHKqV`CXK^|VR)okc!@7|C|UIU=CD~N)`_Ta_lUn`?bTrw)dhg%}!K8SBM^Q'
    'qCeGv&Vk-a&swp9)v2WF-}zW9c2#;$#_A&9>UQHS2W?e*)ltE2NU}K-6@&GM`kg`u0-o3*A>juu`F6l{4aj)b}Vv{c`)m1m;'
    'KeUdHuilsQs?+~b;EoGdy-4C?>(@kGZrK{s+Y-^J|Kb;K+}HQpoHBnr7bNq5vI%Ax<eUTUFoMHUgE%ggh85a1-9_-0$uQA6>'
    'f86Gy5Q0Vg|RgT}qX*RKC^g#On*%ib?c`{flb{IwahKPq351!N9d}HNd3-7kMSD!oi6^hPtPx;Dy^Ny2`(`k`OKp6M1YGbz)'
    '3sCKKc{o}kAgFr8&Cp;xv<5->T@(?If4TavzpKno`K-wfat@fduv=oyKG$JjxbZ)1yxofpy%&ZO40PP{?mPHPLs8H;%@f4@K'
    'NLs!AsBog(l?KkX!|#_z2@IcqR1R?T~kqN5UO&nFT<%#iouqe<ul@BJRHLvjf`V&#uYFcB}QOB>U)|V2|s}gvlBm0N4S*G_4'
    '2~Gj7QZ5VrS3ZalpPGo65hBgBySLdO8b*Vv3$}$AN4Z5NB(#?z`mo+FTARKrKSL_lS}$3iTXuCG+eqZ=D12?-v5>Ik_^88DE'
    'xIh?&nGsspkOKo6r4RXcy6i}_C}9+7RKjy3mgPC9nMiZhw@$lD6F_48lsqX@IM;w5`o)L5qU2T_vVgzG8KWDCX~wuSsNex)V'
    '=2%H#|D`h^(RCxrSkNc*|;XpMfZg+lw&ow{T<pIV9bTC3;O=I{{3od{wp*>G!jb9xhEBx-%iLU-s-cS1g1oT$o6YL;xL?k+W'
    'MZ3vPdj7ZLv4D>Q>`lU2#1+wlc{a3}hNy{N<apV!<QNu5X*PxIJG5Y~3MGQPJv>g+BqLq08~Gn4nQ1&m3iv(!rXwYR(3h(U@'
    'x*j)s$cRu8LvnSJ?IE&XZLhSW|0WV^U{NmoIo5KZhBLwB?d;i34sNL2RC!>Uv8kjG?+KD$`2bDUK=*fLwf}UzJ|1Uq;bGeUx'
    'MxtwN+P(wabfeMr3U){G}z-tklHqFQ#_}!hLWI5^Wh!Jb#hbBEv@lLJR-Q6{g_pL%_56oTJ=*ph5oF=c`Hjm9f;^!Brq8Wu1'
    '6w+$=ast$!^%(EJ#S`@n9^;mI>x@3B;|tDEno`ol50**K3B>&&L?o3Wvg#1Wl9u$@o89KJ>>4H`#fWYsP8wpM9(E8vie@J?c'
    'e-d96(*!FvVM!b`56=3EiyUu2v<{07er`YW*hc)vmr?w7V4WK{Hg6djHByAO^mOL)pQ(q`>_>8R(<U#yGh}xK3uRiOw7pnN2'
    'rOXu?-dSVwYi_^SJ7q6vC5acw@H=#e=$LJm;5;U_F<G0n;elC~@WdmGJBRWYr1dix56ogfW|(gDKOpfA+}A)~LEkQrC6tPpv'
    '-XtNq#<E3l8EW)e;ghmzYz=D_QXPu&Nx6~3i44`dw_sM4~ZM7V^x!fxTju6muxa+N7H(An*uJ4$s5z9U*ec9OH7E^pd^$8gn'
    'yL3f}zyBJ+-Xp;9?XMqkiq_w-M3H5C<D_$lTrs#!`RUD#A=r0q;E*OSINqvOByxXTc1Y6p#02y<cr35=TT%1#v{HgB%_gI^e'
    'F@G#Tvk=}OakbNNR=S>8o#8sd4FCBAV2s;~-$33@LN-VIiS+{!p2&=fZrMN(tS)V5uFRQbAOuwWEzJ3tpUiI=;Jsb8Fs_VHB'
    'ud6iiD6@sO$;Oz04A6z;=VNgeeeJ4d(4$(s__@%tP-}NV8K#^bo!=aUrRiWB-5D}@_Rsl8&csN<g$5Fg{Gq4?dK=}aFSw5E<'
    'zGoGxU|A<<-bZ_vbp`MsT1B5lX1|!wC3G17l;sM};QGs{HVjL-OO3sx?^Hy<?SF3?Agg~lu=PPV^B1JG`+fMz?fxb{Ei>z%p'
    'tUH9Wbu2o`MUWsXCE?o^vg(2UrBt?-O|owv_6Oc+ySQ)lWohU<zcl#Jr0&&Mkr4)#Z4foNxQXHP>0BLWO)z_E;4gfQ$7*Iv*'
    'jtIx>u<5NZ|LL##edUT2>)S*9;;e_6ZUDCn^TOda_7;qd&G=GQ!gDH?A6H`cqotutml|6TqY*3j<Dk4E{%cC07MM#~zlUIVN'
    'hflk-!Wwb(R37GC?m@d_!yvq(?~a17e3LK5^OU`^ZH{iVq~KGzfqO!r}=NahR<SkCozAN{>i4zE%HAgYRoL(TbX$PnhrMd8u'
    'vJLyl4LXy!m=%13)6ITBy=Y23t36aLkVEKNHFNy~w*Q6_UKRe-6_gaHE`)<{u>PvZc(3RdPfJ<vSOD*~FBv?~>-O$?*_T$Ia'
    'dCF@bBGFneC;$%iQ@5ZrVK*E%m*`HE7?Di-VC8p@m@-4AZldacK<!i?i|UFTonk`R>;2W~QLL7b(Wki=ZqtMxTxtMuUn`UWu'
    'bM1K+j4!DDo<I>0VjI6g@I>5d_JWwAn#d@5FMq7b1%W`Tin{Q8z_vwYlT@ha+}8B|JaUKb|&Z9dcLWTEf?aRm>IiMp{}W36X'
    'p3^2<232dxQdpd*{-tCo!jjx&Bl1^gz{}Pt!s3E9E+8-#3WGl)IbDlg-mh1-Wwa`_j#Yt#LLrjFp7_jJx6!o1t@J=&+WNJ_q'
    '8^0s`n24a`2Q=;H9KbA?>zvTBF41^^oh#D(A4UqDhil((wbz($LMqv;S|N}-(h=ziNDq9!CyYB6DrnDPA~CP6fBDYa_X{067'
    '7YDbfA?y%kiM_fs!^rK2oth%deA#pCrRa(b|FjPP&-^N=f8dJa-3%P&e_v!X5f-WaDm1f$U8`b<U-j&O&WgHB|S3tn{dg4to'
    '5UdJq!f_OX8i&QaOkXw?8CpHi{lqjjF)QJ?emN^cng6ZoGm8$#fhV<lR*dyHgcyf_%3k(6fJ&%vKjK2rFAel~C?vtf=1o;UO'
    'rA&|&t|O?Yl+sje@kV$*&EmhP|t)|dYOrD3A9+Nfb?ls%D$}9_Xvpyz3_`0a-}ZtO)!AVC#T_^7(+?ed)rc25Bp0^8T$XhF@'
    '!wQ2>kw2i~5@Z<|{Sko|@D`3Es~%=By2%BI32Od&&QUhi|9k9o{fy_)`%0q$h(vSCCj3v}nPzB=(D3T6RxJdi*!{mVrV%I!I'
    '5BA&FaM9W-piXq@}SjL%Ms#HmZ@4Xpgw5o5#K6$uHn{F`RlwY2AXfD0b>TjRMeCjPyYW|~<Dr@J^_%D!+ruUZdtwThzL%Cd{'
    '7<MA3Q$UHS4gXkC4O<1Si)0$G{T(Lx1S$zc2y=he2;4f-PF_mKUP%7l6e>P-HwjS+rZm|&uOcmK)m@0D}8qPvOesyZ+uz=^{'
    '$qDtX6BDwOt&?yAAmHvha?Z1D#oj>@Hyn``O}AH@wLtOU5+0Cl)Ckx-K&`dClmZdfG6|y26Om<^m@vQwj7x1cc@3jQ-0oFlz'
    '!b?`G?P?oB++R*q$GoZeC{wo)xaz+9ZFR;8_~&oMLgb04Tbb8M8C5UG$?7)zpfK?W|`yb4W$ZQ_yaO(hSvxT)=ph0^VGOq(O'
    'Gs#zHMhfodwV0ciAkr_088sQ;LUB0e>vJ+E#(Cj%H++jm8&8-f@`4N2%LjR=Ljm*XWI&YXvGF^m0r{b$&<k_p4(IEJBS_#*='
    'f8ij}pxp&Yf2l%AG&^#A&63%XA6_rHy+LnKO<8$Q3Gyuivk6oF4R7D(w~jcx}CjDh#zTn%T^@v@%WNj95{nIHO2dz{VUF~9H'
    'l@yFfHP~*pRaNH+Af-$14WLB)2C9aF>VsFfQo4VeY?`vYW#HCG^1unPk>km6lP3oCRV?|Bslk8vAU;W6%hh6AB-K)WI1L$=>'
    'OJVY~RjGOj00}JPx7;v$O#3msKsw64R@5OfxMJLD5AOULjSzR&-#wpw(%}~~qvQrm6zt$p@kHa=U+P>C(f~uMucxIJp&;2x0'
    '3G}onCXvn1lFDhe@!~AfRx`{KDF&BhL^Un09muu#VG7gOmAhtiU~zvpsdSAHwE64E735GUH^nYi0PoaqzBLbN459ly4DqBv!'
    'p6{q)r;!Bm4B8gTm<h68O|h38M%cISX#jt_k{Fk*EOnpp_hp3zxA74F&R~d}!4c8h5bm+KQ20R0+gH$_*Phw#V-(Y>v#vu$1'
    'm;fn=5hSL(_;zcH4g(^et3p~`rZ<y&RGOSb;?I6=2ByX|7(p|c7Sk*&EZo5pQ7=Q62xZp4d#;tvBG)_R$jD)CN~&|B^ccuV^'
    'Ljf*sTYyjdL00FS71d_-GB}2V<vBYQl0ssI200dcD'
)
DATA['g.kinds'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;I+UkEnNTr0FD7{jhIl=qY%u8{NX!258`dj7$UCIeJ)LC(BA-rU77`VvNs_ia_|Z*D'
    'UxZ;MEPYNPC0|dC4+}*T)2!l##M+zxQen+t`f^!ghS>JihjP-n1+=8FGP~%Ve`}Z7N0tH8VllSRjx7*a{#Ct%G?NMqa7MQpm'
    'k^BO{eaudGOPwv#TK2wuNSqwakkfc8Ow!vQUJVqbt;GQ{ooa2c#uWxRKk}QE%ZRGH*7tysbriYwSrTP9G;zJHuHKfe*)jfdf'
    'IYSZI9<d{<P`+zaJYOL9QftKg-i^=+f@%@vZaNBY}PGr_2Xo<yDc#9-n#LYdo$I&~byiY^XHU#8<An3+p_+y0;VqYkrVmy%@'
    'kwBU>f+(~TIZDFUtzRL|(A^-jVclqxb*u423t<LXeHRs-L>HHHntd0wz7mKt@>Guf6hHy+~Wqu8ePC=B`q8!y;MG;IJs|T(c'
    'Pm}zn=HK!5L}z~CPBNG5(1@9M1CmNTeSKyzYDklz)hL+vx&M)at-FRnWx?s+J(q>361u}>*p+jPuVUZw4e1AEJxVanGV;?GY'
    '_C{$ZxB}6^r}d|(=fk!#Nk{?Q-XjW1&XEVq^bOi1P))rw$qq~wSkV0vE;!bb#uk`BF9NIq|tpl4MlZ)<Q2)xdl$<vUP#M$3~'
    '@pH_TdLd;vaYx&DfZ#ZLM)YMLQQI6;|s@<8iKWr2)U*YyS3w)E9BsSc3%zQdPCNRUGhct?vh*uTU^=8<i|KS6b2LuXD>A%Ao'
    '{MJxT*NF84uGA&!v-bSo9QhV+l<YQC0ew$*WGeu3V-9>k=C-)u9`0Nimq&2-tg(!?*_>%cd=%yUHdm^f+VbGt#Lh94CYn_7x'
    '93;PL(BFJX(ccf*~eE0!pK)gbh;UB#W%Eo@I7!$`0YR)E<2rp1e^w8r<QUG$N_hT!}R~?CCTB+1zP;86ZtV3IXRhiY*Z1F=6'
    '*g?D(jhc$TBv}O0@4AddE;SjSYQK&QBJUzV_Sr0Uq}08*)htAyz-uPl`K9}qAx~mO0?HDROca!|iFBxpmwt{aNK=Ws@fuhl!'
    'W)(%p(@1QprH~y5%Y?64@v-!1~}n1xsR44+wwN-BYc@8*bdVEh|BTw?1CpBK6sm?MkB;t-q+y}aoP=&la-?GFbR7MUF3NFAy'
    '0SJ>Er>~S3kwYl|x#@W~)hSXS5EfF_<$FT8#7Vq_t<fzap=JydKt?fi<OG0f&%=f{?BiDatoe<rZq0cqPqF0niICp%2Z}(d&'
    'i+cYj%O_e4mqPe5$+0ma&Yb>DRlQbljwb^S$$wc;r!L|#1f_JjzFLe)>=X9L-nsvl`xQY3d?AS(d)M8;-YtCec~U6&Z-aqPc'
    '(u&1x_FffmohA1c2(BQ!D23{&Ss6{<qQ0z4L)U{o8x0-HdZ?+^jH(k5DeK|gz5-c!SMNVX$>ouodV-O<jV>W%Bz7;3N5c+Yk'
    'i)fl@=|KaOkAZ_2Ls5MPRm`lPfiHwsdPVbDtteIEHX%5CZd$7RfJbJ}eiDrM^QNZOk-&o<Gh;w!CLpH92AHK&s;Z%i!<tAi%'
    'W5XSa}CEpG}#J_HoDdrVPuAH#jYl_s_8?M@8!{iKq_lMJ8EX6psn%Gi>%pTxBe5HGj$7@Ji<U?qJtSj$oB2bIaVwNj1VC(gR'
    'D$_=WXcVmMDK<!&3!DF^c$ksTxE1<!r#0+YzwTxhQn`7AA9Xp0P8>s;Kd}?JL6&wWXg`d=GSEypS>tJ%U3BLCy~7dgZ6v@yq'
    'nH%^II{4Yu-!r_fueL8w=%EPR#Tjm{D;Ax;JWP_T1C{d<*#O(2@@+t)Cc$6`L3uy@T^8!!NgMYe@37k+WJ$;ijk+@99z==6e'
    'XM4^5*pIValiG98g7!cg;Oy6K)u~YJDBl-xe9OU|l&n0)vcO>N>_ZYPF?iaf`;3ieCTuw7^4D8F>7&V417t!&#L~(2TT}Vr&'
    'm&1oU-IzB(8)Q17-9ya{(aChV3Gh97W6I86bAfsA2vof9=~$~(G_4b85KvmMF%m^%GjzgjzF2cE6C(~+E}bv?N{STrkwo?>Z'
    'DNPe3wtNuAt5jNQSNJ}eymVQZE+XBZF<m|gfOxaIloD$M(^#m{I?q6Ygjq-j{-5rv83F=TffdBdI?Ps3`x{EeRQ$5q_)P$6i'
    'p%pt&K2iqcx?4JQ>9e9}2`|^ElUN*!XL&RXa!``+5#uZcoWU7hEC0N9{84py4}K3_D|}#5}BsnR{9!;l0z2A`cG2lS&O$**f'
    'GTo$ix%9aG=P7er`Ki<9^Z4$%Uy`F0c~gJb<3x$W>DMi1B+D1xyU2#1sKR^r#V?aG4rirP2^o!*1{7EW;;nK^JtFkhY(KmD`'
    'hA&EkUkR`OYsRr{*-8y(0*6fH%zN|wyt1R(V(}<Dz5aOXui7jG~yQ$$Jc|uIeE$=;mqoM&@+?99lZ;`ur9p*(1b_-5xH)ZiT'
    'V%aA*6pW}2dsQB>)ymrZ^I0BGw3o15I4fWrp2;(qe(Cw_!=0)OCNrhX8>aCZEpok@k7*MmlSI(~^mvFxEfv`~5_m3MkUzie5'
    '`YkkD5h_Hdh~UnG{tFZtrlf*LF?`~iWZS}M&(p<Rs0h#1`O6@{IUmKRkCajv0oTFz7!LZ$8CU>$$<RZF`?Pr{~%zETuk-kJ6'
    'RZq^Qt<Gffm9Wk|SSA9$qij3R=XA3@y%boDgQl;M!t7LCk|}RM*uqj$x!l=W)5l{k9=E3ES}CqG*vd&cP)$CWK{>7-i#|&bk'
    'NoBx|%k=RqhrT;cj_#-g|5Gx?LyCo-0z{BtzIEhjjJRz=iI>}2Z{r?ixRE&j5vjCw=Y3jGkT{pyX^+y?4{El@H~TOd%mO_sp'
    '`aY5HsXtNfJ_GIpY1e5ZllsJl2HO&S-HnL_&s)y)e6k}}?ySN_BF`iHg>Vqz*@lK1SINC3?{(67UZd4o)bZPE3^oUnrH=jlZ'
    'em5@bb3PoOI4CubQf|S~7kb+z46E>ZjZ!Y@*QXz{7`dkZd&f!(I<1x&_9=a;2LsN&^{m?r2M4zUYJce8Jd^00?vOOHf)z9i*'
    'S(X;<q}lUvkNINwh(KaM!kk)I2@6lDHYIC{7kUdR_G4xGp;z7E_|quSyVpY<?H^n&;nq@HXLj%-j`DQ&TEUuZA*mxBtaxu!~'
    '0c#)tkwp+p#DUL;q_yp$B5Sx&`Gr*Z9k}%dcJ<p-`hn+5!Wx>`CQY@5UMZ3VTX7LJfzZz<6Ezb_+e@fS}Mlj=xF3>KG|_a6V'
    'xG%w`JgZn?($5)~fMv%|xQ<(b&w+#}p2s;&KLAA$zGw2&}?`ALqZpKqy^SP(g_niL@vIikY%=g0ZTM9W5ELw^dnp&$a(sm@$'
    'PdIfN{>F5$z@r8(HrD6(8v0P2Wui-U4t4<z-`wSdzq%Z_-{V`moD7$Ty46*bxK+p}vq8+jFNxVEUIxajU>_ZnI=CBiG+IrW)'
    's<Fw`>1KVFfQtEvzIoIXnx2*sa9JgM<9&>F6Ah9yQxYu#&0+a@v3r{soK}$<4C9Trr8DyFy(nvSB)_0}Dvih9J>%Yvqk8I!E'
    '4Ts-Z-$1f&%(w7hA{H9{rdk#7gi0wgb>P<MBk^H&f?i+U=z5!(^;h+SiaTl*E77^JRY7nFTkz)(zMgx)qXOu@v2)=XeH4?r@'
    '&JJ0HFkR{P)}*k~G`pu18z<j{a+<EpQUNO$|%K^n5bSUU8GMp{+IywXIK5imF^jtg8+;5-<UX@lPsLQ+WxUmB73nK9+bu$N~'
    '<Y0Fzc8*?%YGIM@Fzi*eo+EbZq!vQ%Li-`+c7FQ`U?_Qu_s;&g_w*9kyz2Q{yMIs`mr=b$ru8?(MES5^bTfIH01bgUxz&)PZ'
    'XIs$;tncI0Cy?`Kv_dQjx_aai2ZmZO8yxm<dkkXH?bz}aW^ovp!;C}$qK9?GbHrBl|zD}0^g1NTlx*?A7EZf;aeahpyGNqZK'
    'W4k^1qV8Zb=)`hF^M&?s#m3v%@v)ifO^M=qAZBe_4=|KDIaBr@t9lG*{T^^bVkz}i)n#+Vu&C({+SSus%A&P8$Y_({sVrXi@'
    'aNRC1wo%HVkl?7DK>Npb1bcCi><B_O4}>s-!7mJa!xQKNurn~aM!BVyP$un;WzRLpZUIR!HxcmpLT~4{q?yy`ecx_$ILk*9Y'
    'fC3r+<TZQip}iIC1)rmAmw<+%5*Yz!@^YJKT}!i=k7f_tP=GmGtHhbm@FxX_=RfQL?!8M)0&f=St`1miG;4TC{kyaHQDOu4X'
    '7<!T27tE&Yqg^#*b0OWO=3v*m2(JG9h$ME012EEg=&!<h7srKBC3mhb)^0=BWFetFh)-9{40I~B9CqgpxsRA~Afc!vm&fZpb'
    '3uv3MLS(c-r+lcIZ&5?jhw=6@IKhK+e&Ei)$BxPgcO|L2KS6>A<m(&Ju(d$7_0Fozn5E8<0o9h<VoFV%jw9+Ax@mv+OjC_=m'
    'NSwWu^=>^L%0uM@XkPdIP-TaP*^SqYA<PuhnhTr+EpCptelv<f7ZyHCAwgPX%_&c%K84M5TyZPWb?nk{HzjO0SfQ}EG~glf-'
    'w$dzjp?*(y59A#DI^r>oeco38p%D=Q_bPc&2VS*l4zcUvY!QrhY3_j!%!H)^I~H-Z9k`BLW(W7@*l6_;&wCJrSh~FYULDhC`'
    'E*uSFNEfi_P#d+7w061n<dRmANPuq_!X}D%fCrg%tjz$S%K{RJS^8SNGufWMAtjDta|OY1Njp7W}-D*D;FqJkW)1+c`>|5`$'
    '(&!E%9g_kFPnx5@(c*L3Tkw+L?@;^@Zk7~GGGIka1)tYK(?S~wx<|GohcD@z)I$<=goWH*>kiQQV6-Ez}rB={``d6gwE*ur%'
    '!MBfI=NlOc3(`C;ZoA0CJGJdD9Bb77EkhC*z<8JidrQZlAI-j@g>2yY<jV=YVZu(%msjFZs-h#+fC`B%~u6I1U-7HuMD&xfd'
    'U8;^;?xVaQ9{3dHm0;!E*g|Rds#n(vj;csxgvxRSvW9h&9{8j3Fpi_dZ-dRl{_}L&bVB??aL}!?GZS1)XpR=2<R#%XidhDTt'
    'YX%`$C#F0?-STpe8u(XJLTZK+|wl6Y1oeOTRyZQBKK9{Sv!l%mSLxbrZbM65gfG1>-v29;Blq_4z6ucJv(uylpGm4sPuis#='
    'WAQPe8QJ_<%|@#;46pXgU{?VNZ4M6QIGKaL4~12{+|(;a`Xb{I2D_Z5g2^GdW<Rv82B<y<G{1m{{%&Eh#hPus}Y~U^yW0a+p'
    'hXTKZw7q|4-(3WHQu9}2%STHWr7<h)W@5F4u3r6WjU_T#J9ko0OK4@%l)VWFin0=!cJKUcy_n$6b|l~t_0IzAV%A9{Gbs1m%'
    'eRP8e2{LkVN1}C52n4djs3(yJ8^P^B;@+pz;>&qp&X$IYW^LF`_Q*tU*7K5s`NgG}j&=jfFlsD}|>rdgLkMI#SwfF3es1aKe'
    'PFYaq-%^OmbD?i2ZOmh?1Fq|??BX2SSeBde>x#1&bwCFxv!jNVlqQv0D0!dlPd2XEc9CXjJ;5w(njha_Gw}dB;f_X}Etx%zs'
    'w|KKv)iIRjAr`8yNP2%>~+;X0ljQ|weuMpI$6G;j7kAww^;*m4`d?P%{?$c#9wkb{xk&e)us2`!BhdLha-{o3pw@`ALYe*IK'
    'j&@0sB9y2~A`Fg@zN}Ctbt$w$4FI((5N<&Z;;X=LY;5M-2(L$!~}~-`KHM3JVkoDVswUZ;A(dFc-=6YequitV|V<=GD#y^js'
    '$4bGCSka3o{=?zdg`?Z))E#Vm+8$?m8VFU~lXSs-j{{WZ*G4Rz!XRtTCFFx=s!n8x8V371}IP4{$bA1DQaev5+yxM>WP5OBt'
    '>p!T3e(@$oqFBEoBe*qiWF?P5bk3{o~SbmaD@f$-C&QmU^58MRDD}*eVTQ+Xmp)FCjU%ztlO})ugN)g_CDdZz<RHziS&)w#~'
    '3hNC*Mw@y4b6h66%JFPkMArLT<p~e&qMMO5TDG$TS@u$0hnNS;LuYG-_<9P<V&a@FF6AB(1dfS9{9~OztXR2Wtw|{9e$kHh$'
    '_nia<Uv-+wamT3--9%{d={N8xw0@GM)&{YY#IpFo`!e6_L5u+OvzIjWjkl%w<P=v{Xr$MJiT81*f4<0r(>DI263_knSSzItS'
    '3;-K%Ao^S8-~_EvqrvDvlM2WtB%2k3Dy-8eXy3Q_gsAaGOyVEAK}e04Oa(x^t?);P6!8Yd%Tx0FVDswDG=fTatSiFbt5QXX6'
    'vb5XuB{D^^mlW$4SpK@6yG%XA~&_@Gid8^7U@xU2uXmF!bfE>Nu(8{%WnGJ9hGl<5g#24Qu-Ekl`|Cz<Kn`06a^1v34QV$Xp'
    '0xp3I7*$sOjEBlI}rRi(B05|J$jImpIp1I#G<R&C)I$>jD|E><3BB1n`*ju2hI)nTRhaU>e?uZFEE|VN&Z|+vEBwb6I1{0mg'
    'fmeXKp9%yF;;(rb#I*hkaoE~}wA?N-_P*;hKb<vgS=VhZSFv6I#31W7S{Sq!ErE&-=y6`>B9mXV3Pyv<_stJ&3RtK&z;o~vd'
    '40TxA$-^OUxC3G<`bq3#6b+u@cMXgzH>e6ss)c9edMINY5_I?24tsTEa_RyievDzrW5rGdeH;k*}CEWyE~#!U}&J>dn&I~lY'
    '^2AvJ7(aAp}z-10AzqRdm7IiG1n?w6vY~!04W0fZO+W#Iv!(wE{F};v=&Cvo<88O7?(?_0E+UxZ|g;+D+@ZSrNVT1Mt?G2@^'
    'u!i!O#0>XZl8{mK4X$UOUJCe3dz-+XPl0NW|;jho(dq$y?#HE_u8;2(L$II;}hs_fqdD^<Ctto8bMhK1+k)ljcE_878#+4Wz'
    'TC=j_G2A(pepGsAWIx;$<T7oRE8O8zJn+%v)|3@buXIYzlavV5kk`P`yU6VbF*b+2j-i=LuEZ@ND5%C#izU;xmz0EL5)&N{}'
    'Kw<Yml@GFVyWhNgA-82phW?{0E7|8ug+;DQ69e@dYW9FVp(mU}{)6os2!Om!ZPuflUcRui==(_w;>1!94w7=?)7Uc84ur}HT'
    'MHI;T`@mSPIz~Lrxl2_s?omw+acH~wj1rG{o1$IC?Bj~2>WN3tRu1=cG58Krfl`oDY!cwK<zhVa8iJ6Kyc47x+_tKI>*A4Tb'
    '<d3J6kGMr$8l49vl(hGjG`0ky#UOM>5*396aJ!1%j`>C|*dVWGtT?x&Uoo#3>09Qm2WaL9S?e#3E4ScF!)GtHVcOD!*I($3x'
    '*8-}*x*C0#JKpGW>n;fMwjes)PD*ArTjihmd(s)MA;EFGpshk~G+Hf!+Q9OO7+AgPvL?D*2uzz(5yYw--A-Oyguy@YqD;ZtW'
    'dUVBh9f%Zep@-xPA0JqcEx@(jU<3cW4=3L1bT>NA3c$-Iil^Whu1^9t#)h*uxRYmi;M`h}0spc-`VyD*T9H3E4=&Ni&*?pf%'
    'K$Oof$(xM@!RHU>57<<aW`(6?635?7R>f08oLFyX&bR!zUS3x-`PgMB`A@&AGNK8TgpvHGJnC!%q-UmvXc{#uQxkB7!!-<F5'
    '&sbb_??^ScC#-ku7qMFBzscj0%H0<7^}(yw`z$ym2j=I_g6He3n!?0?SK6l?}kUPU-dz_OVoKMyN_YTnSlh;c^3^fnJ<AO4i'
    'K@)RV&eC*CSS$wBvgP$TNoGz&Hv83TSm|H9*d0t?77Kc2!q+F>^)8gOHXosGU!Kv@XV0ci2RFjKV8Z{AnLu;n}E;R6UO{5X5'
    '^7B9Sgm8e!|SF-Qo+<p|R224<M;z__Kp8#K)B1zOi>*Yu(hT~@3r{bCbBo2vRKq9lW}a#GnGT{hkr>GbtAdlBf9=Al!dL{H6'
    'av)GS*O@_=c8w%=)Z1JT%v{UMb9HkjP%P~BPA0|Aax`zgL5%1AymK#|?c1+Zhd+P8_4Xy(PWbIWS$~oyuu4oH3m`g&CU}<60'
    '(G_<IMqrpjnrn`ZDfq#{m~f?;|J70-E{!Fj4jG+eS1h>yF^sb>_P{81mv}U^kyDDY>!*Na8OiQNog)GywlLm=9=2R6zhuI`N'
    '!2~y#trqUMjsb-S*zNS{0G7w4MQ4l`)W8C$o^WQ_5a08ow_oiB)X-%7?A{>6T={dhF@aC0vNR`-#ECE8Qt89D<+qHRWif5NE'
    'QblwKw8EVahBOFE6uIJEG3|O|E{eCwdaAH9yE*RPyWz)+D6{7+kJQjd6eLq%en}mJlVO94nEF$*?#LI}}IKe>?Vp`32Mfr}B'
    '))bk~nIXm;Sa4raOd7y8<i0daY@TT?&$_2gf8A=hG?)9{9o)vdHMYvlZ9O3ziP`b;ZnjGmHVhxcYw!%}%HZwSYQNY7y8X#g}'
    '16qtkcJnp-lS_F>6J~iD4tV>6>A6?3YtWE`-{7C#6jHdF<EYrkd<G%^4r`<#)v!FXx=I8e!KRbw0KE#LN-35>thQn0h1GN}y'
    '@K_h~9<Kx0Zm712l7%!c8La*do7+|h^Xfq%qlv#qOuRNTMb>x(ocUQTM0G}=J&pi5ez8)i3y(bjxiGLjLr*&l*VA~E&j5Q;f'
    'GG_MPT86guwKoP&Qkf>)?ct*>yMO>vc#_ioB?ozN>R*5_U}f}hVt5%JvCIWL=`{!&Wh0&21vIUVLwgK5heNoxRcZ6;r4qqAE'
    'gLV9(Ak*KXo*T3cL=jh#;dhQ2A_ZvnoAeLtEDTntt_{P1*N(;XCsIHF>O*bP%^4&~GnOeqi=tI5o<fA1~};cusyxo{2-cfF5'
    'JfF+4!VWenQr{5$(z1MhsXi^2O<4R}$@VkHo=J~~H5d<ZYP;kq;2BdMohnWpAzCp4~8^{SqZbVsqLC$AA%p!_Hk2A$Ng)0sv'
    'B;=20YTDlOYl^Qz5?p^tJ#EV)yeO~v}^7vGwp9~j{=2gp&Ovk~hEtzol&7yt4#-WwPQl9K{@Luk{V_}4r_re1dOesO6Bx%}y'
    'HP>IY8AAnEY`=qyhD?OHg1KS_&9vb&x*yvsI3CyTEexXvWpz1{W@rsXV}`^oL^%am$TGeLCD?VJa)u$KkGV7(Ogp$m>7AZMJ'
    'P1?PQBVp3)<zI3S)LA{r9VJ!Ay={PO1r5g4X}+ThZEgve%2Atk`4s%KnNW~wu(E?$mwv9_rv;WM?{_$xS&!1_u>>)C-D8)QK'
    'nN!w-Y!>dU)2Tqdf@6h<$#|>T?SbN-XK#F>)zG2+?S?EAQ@1e?BM02;Q7t#@g6-R4Pv?-2n)x1PK&wxM==;8T23P^!wtJ=_$'
    'eyC6U^RcMP%EhD|j4vY3O?^jhA~E^V&uGNDMhAjnhmg6tpqhN?y>*MV@y#XfU_LpyO(e!{~1%W#!-r6yg-ct2sxX$V)^!3MH'
    'fkZApXi~b*Kx6b4^OF&j;p!C`jn|KsxhGMgzzp?Z>%59vl`?%jt)aKim-(syl#&KTmbZvI_+1fjq?ydSCLnmL&G(;NWXEzhI'
    'pPb;+pUA37uKYviX02a*;KM*hE*N+PzL^V-a2Io~0h}aH(MmC(Sx}Hg(Tzqs_xkEb>ci<g`GtXUiqvfO=`eZqPes%DeK4iYU'
    '9byc<Y8g2oe_u>Dlf?eRr12d)U;gspWU6WOxkQX*3|GE2jV>$ciLcvEyM!)7qKf?EbSKQs!B7bxEke=NaOe+tUZ<w<Sqf89d'
    'F}R{jBOMYP?9)j$oMu9Nrs1bBCim<^N+Fw52m=?9KmOI>ETP<aA!*>coTU8bbJG_Tk5VpIa5=%R5SA<-9n8mp&L7g)L~41~+'
    'CG<T>ZzeA$UY<GNTsB)FXyg^IOL@i1i^4b3tMMe6Zo^hu69P1>ZS1GY-lH`S!o+2p_ljb0-{B@c%uw)1A|L=RKT%z6imAf!{'
    'QA+-cj8y!JjS`krnKq9_^qO{$Pn4+$~kX$|&5Qtd27V-n|XpW_z0<gU@hHgq9uACap8Hx%TBRAZ?#G#QrSYQvfYVFF3CJJww'
    'W_s5PHFkv26#Dkvc)^-LOc*g^sUY`{OrXV1-eASRbmP)7WHW5Of@2vv|HR}~Q*FcrD!%q*88|UtDbLo}h0L+6dijGZO-ylhw'
    'IZ*Ra$h?uzj+9W;IYJuMTF+^36qpOopG3>6C6%Yj?yWi3O7X@SJ<x4n30nF?`3T7vE^bWI_`B`8y_$cyXnuXasw)(+t`259;'
    'D9ePRdyj=FGAyBAC|TnNp&0tkBDI;!zYa8bY`!rw;J-`q-jw@*qTWZ$nmarsf_wzV!8-^v8Nxh78t7=oq=FHKWO(LaXxv@nb'
    '{}+Ksm@q%#)Wp02^!hUnk^Grq^GR&0}L=(!5w{|Ny(je`vTz(KFig>m3=r&Fdcwi8#Cz5FKY>iu3scO)F~B3BnU%m;e_jxcu'
    'QRi}d4&Eu>f-gJbLUx}hV49BvpA^MIj-Y_Y@a4Bz#uQ2thGzkIQ7RPRsx&f-ydIaUdV(AeU^9Z`Znsha-CIerN8Ybe02fIt8'
    'rdHjv`BVJrkf@gD8Ti}V(9-ito-14a0h~7?4m>SpDAP$48{m0C$0z@NW4LEV%KxQkpK|wML-GAi&_%C>VbS1|E?%&R9bDqj#'
    'e3BA!j&^yV#Ie+8Q5%6LcrmChJp;fu$@scnZOs6EF=uaTc#w8;U@CSMB`IbQpp%ca^b2{%uRH$s^3WAcpmpa3wMo`mG_jAtj'
    'O|&AAS&~jNsLC1CtUnEX9Bi;swQP{*A(akM{$~d%fTuCx37<BmF;wve?N8>`xshCG|o044F>qjq$l7gWN~j?78a>F$P<=&UU'
    's`CEzj6ct+VS*uE8-s3e<g58~Z8-hrLQk5un1#1Ar&ZcF>CneyQ8x@j@3FH)a+*ZSn90Hv=St>$xN^HOxbnDqu|7b7{O51l>'
    'xJ)3rGLkTgYC`?vJ#<RwVlYYt;2<ugiB&yT#;wtpS80r;Q^8i6;WGxVTF3O)uQVO3k?=8;-`jEvRLs?J0RBH)L@`GS3aR$yO'
    'c!Qtt_^HT0#WuDVK1nK~5;r$d>J9Mb`nbN(sBe0*rnB7>^tCS<S+-?+JF8SB{kQRcT&Adk%S1SJ$k7H>Ml{1yhBqUdh0cI?8'
    'Hf73G6d``jsriU(~oKujc)_?HPyf2dcn{wd&H0OSvIc5K|;BSvXUnH%pbcMkupB_pY}i0gvmRXkv^!Mn=F*EOmS{GA@(Q1Pi'
    '=&PRHMi5rn+F6Q(KfMPZzjm8eVh+U#)7o+?T}pboMzhKXH`<<uVze-p&j~W6lbkXaw&Ac2C35clhBiN4ib4=%x%Pel_B#gXu'
    '-q1L|IU1q0_|+F*8;2+GNjc;L&$Dar^sMw6QtaJ+hoA*An(rV4CJFSa)+u6w&1SAvETWGGpq|LeG2qd7kimg6H}?a2{5%TAL'
    'Aqeu)9T$F0`Um(O^oo(ojbr8PCAGJ`sdR^_`08yHoa5ALag8Nwuwu~SjCB%-H;SD_@IQm8$DD?p*WAO5PR%}!f`^@0g3Lo<7'
    'z2IhcNhzppOTv<Yx)iuodg0-D!>me4<zi<-+E<JTi}>Kj$-2}F6-Lm7=|niXt8Zo1_mK?tr-0r*wtL>;-=RG^smL7dsAS`><'
    '1!bM!;xzd^?wf9UxIMX!peA5E$?PS_9JBU)n<)$&&%!#NnZ*k4?WM;3tM&DSHu}c5aJfMa=@YcV;u+>7^x!emwiGkct#nB>Z'
    ';Kby6ABIZsq4Omq%fMG(kUC?4C<<fjI)tE*fG05KFx(kN<rm#o|$Pe0@I<!N!;pg|ipw0Z$;!J@G!yh-owqxCow@I(jw-Ogr'
    '*L=wvnX>3DHnxe1lG2jDH(hEVT;ofuy!NT<P9Vz@$zHlF~|17a?gCMpy}Auu=A1}&W~nAl3BMRxjxwRTZRp(~PiS;^wq#is^'
    '*Y)zq;qBn)*hCPIjH!(0I@lMUB7y(s|n?g;?74tlhLFrnjnIM1Y2+%u1cq-8@Q?qDX!%^z|Nz6BMszX6>oMN`$FV)Stz6yR('
    'VlrA_%J+O0h^|Vz5ai(Yhcut%68K^^@5~n>*1}Yvj4sS{49H93WP>!E$8#a5^Kf9TxoRb#9iNf1Pi&|XLmT>q-V@tBk9BaA*'
    '<yzbSTd*YKrM-%;$19Igm_F*cb~_Y44jR~hrTM3B@rDyNVn^VD_;Mk!dNm#bUi{4G^)~8YriT@C(DeUx?Orw7i9n|i0;i4ph'
    'WvSx86h_OB#V){$*pVG-%`<lIlPrCG-Y|5*4%jia-fEXv7)_$E0zyML2n#>~uKKyD3HO*t1`;?%siCpm|PB>I8*10;tsW!+R'
    'xFvp&O0UOp+oSKuVF1c2CotLMw_`Bx3>d}vrn#7S)*JGN84^dYKk8`8EljKeU|H?UKR#s@eiDgUCyOtw46%0?J9{nWFID9Kg'
    'Ftk@nFS}+M)xe#D2DGw6f{VUfvHA+a9W;GyF5|i3>6V*@cabi0pDbzf%)<=14AanH46Jk9Z)mpuCm0jOW3_JtN3<EuAHd$`9'
    '+oLE;;pI;5j!Mt`V4MbYdDceW#3noXuNI{M>P3K3WD%G@oT`D#e^4PX{FkGJNKL<$#|!4fv(k(gwB#jZNahh5UNK06eV~j=w'
    'o}0>wig$m^HGI}%l+ku<MD=O0H$XTohVZawUqmxY1cOa$HIo*TW`im#j$#(!5y6qLuM8ycH(DB$Qb~6)3h&uP)=j!bb&UQ`s'
    'CovPIb>E(4*H0D)WeRb8Z(%JD}3Jm%sh=O~lj$3uxVb{7d*W?q6cjuYwvYRd>@4Gi*7#htD7c)u-If-`Iv%BKniNoH4-6w<G'
    '0?zAmSN-@;;{JpB#*ap8r-L@bKn8{&gx9gyxDz%O1=60_LDDq2>J)>;Q(Q&W*n>Hy&cPt0OuFvtVrqd6nN8H+GU2m%MgOmw#'
    '&@sSbXlDbQ>sp(uM!scO2%R+&Q1%^6P(CjwFiIl8W;!hX1G)#}Nu_UE-j9H2?asGsY+EwVGMtjbjD}^!?a!sd}xj1uRZ&Px!'
    'Nj01vT!my77Ky<D<AiG7fL+}%Eng0Ie(0GDtnNcfcBG>5CuqRW291K&|M)fzAEx7@<=)Xt2FoK$8)MbpEn5CIX!uK9go>Qn!'
    'mWW~lU6kucHQ)uNfskDc6DwfhEiq2susF~OY^ci*U4@>>$9yUUUo(zU2IA7UPY3F!eenRs~TacdLHyJt6ZJfHC0Iglr-VW!$'
    'r&k=pA4Y!tK&TT!Vak*rSzI<cdf>2a@IS^nfSN=VFi(8q@TJ6m?K`b_p}0(})r1!z6w8rpBy}oE`*CfGZ7UWU^Kip$4^u9DH'
    'Z&0HJlPB^OH8sU0&&tN4OiRoR?IqqZDv#B#8LQm^?b!?XJ=!o$hJhodrbd>hnd)&q`nii{ijS9Z^%`|=NEnbQ@HE;nCN=n<}'
    '8q0Au#q!zlH>*F%9l-Ietz*?rDa#sQA9t2)8pS0Viy0LSLp7s-}>?e77j3T2vQ=9$TfNe$4NKN4sx!w3YSQ?m`*3hE1*?+Rt'
    'S_}#TsSOPn?_>8p-$b4S?{4>6R^RvJu)jO0n~}qKVtp^eR-lbBp~MKk@`^w`MGoDFuRz8YW>0{ukSCaNmFn)OAmtPn5@qqTj'
    '18prFJ5b-p<rfxwvq?U`WCkud2L8k7qcOs*upMlq9`3Org^Q}PpX74?;l%G_}^>B?-5Ly=n-#N8EeC&#tKOUG2Z+CNOo&YHg'
    'zN}iD}b0B-2+zSkjpjk9Qnb3YOca3@(iY-tG#}BDoit{#`G4N7aw!NBu$i*REkuUOM9?!z`si<`4t4c1*3<B9p+Bl@aIqUz3'
    'X676DIXnZ_r3S^teLj@k9-<Ld0PYhvi83<A9*BMhA}TYkt<tgkJ%3#g$QDP`wRp5r(HAvD$*5ogIY4&P9;jW+dhC^jxWx^E4'
    '~i7#UNLEZ|0&d>bUYh-bP*flqvRdBoN^aR_eMCg|Wo{uag$DuQdO+utZDbx!65z;<L-D8j4`~2bJW-g?QX?S7W+z{n&-v~6R'
    'B}e~n`aN#X9Ja=3+oHLHJAK**ZgQpk-VZS&KIl~Vw0GwPstC+17&(-?`6VK+zs&ODHT3_p08W577FuXQJ3u|QF>`(r=Q7mge'
    'L^$uTpMujCNymEdG0<$n0iJjo9gzA#cRc96aU4LY9kd@<6U2V;*qWiX^8>Pq7O%;M-;lT%n33uC~?*+DGBapRS-SlJZ>?N=P'
    'twEAnJwQws3=RYd$Wm26GzYBX&ZN!Bag}T@#=@H0&746|;-~3=aEI7XGcgHhg}PCzYv@Aq8Yu4SBf0(>~x%OmYkJ;TBL2ark'
    '<RM^g7*I^)URJqgYcMk-aY!r9<aoxdW={K$2NO8+im=mN{LD0+Yi=REhfnrKjp=Y3~SwXq8BP0AaYccIf$@prP@n%J0_fTbq'
    'pQbBVm{xCCdF^*E)UNOQ}-Y1c=9h9!WA#4wVJTYXJ3?gRdt2qXtAct*qFkk1r@SiM?`1sORKnt#CqQvJFuX^!auElR8D{5kZ'
    'iAA)ig8(Pw*!+r!z}pRxqMx=w5BrN)4on=$U)WKzGXPC69v3;?Nk6_u&Hhdl^<#wG&H#u*im^C=#U%^eZV#l(e{x~^$O}P|('
    '*B$8$ee{q9+}x!Ahe;-5)KDhSIE;Fjs<A|$FpF<=3(<`H>A&0EJ|QFCnu?#xT$loW~|hLPK}Oe==R+5&o_6nGmS{t_VhnDOk'
    '1A2V=z`O?qpU<Y>4!l6m0=3S_H&}E+|hyW=^H~R8Niv_Qrmx!&5#S7z|scmvyL^00000?VSZgN;AhM00GHZ!RrD53(KLTvBY'
    'Ql0ssI200dcD'
)
DATA['g.records'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;2^*o8(jbx4=i*vP-M|!Zgq4zC(Jt;WQevX-tkEakGaa3ia&x(_a8?k4k%MuP*Kv~E'
    '={jez)~EWYjo(TCq-bOtN?#Nsb1tR_FDVT9b$cAqcYl?K7qV}izIYrL&IF>iwiEr;bIvfjCACbQx^}Lb*Pu(DNXzZ*F$c_`}'
    'bUw2uXH2c9x%aY#rD5wl`}oSvin(=puysMkJ#zf0cc|6OnqJiO4O4rb;*Ia#5}tsKW`h77heN-X6XBz&wuj@EbJI0)Be$X2y'
    'IvW_fr`s{9RMQ!>FH&vcyyD9i{)MlpzU&hRsKz&gpG)K7F?O5h5H;mxg`IpAkuV2JAL2%CCbg_i<XQH*nF{0PJ|eC!YryXyE'
    '+7{D8%hrRH#Mf0Ab(WXCJ7}>Tl(Zj)9$O6xaGh0;G$_BYkVjL`4bNJXLS1(WHbr$yCc+>{$&<I7-9?g}skLP`;p;)9^f%Bs?'
    '*MkNIj|w|uNNRiW;6Uym=@;36@zX#}df+l(k|W)0v20xU`UtjoS0-npx3_}?=Y~Oat2>>$mB_v;A5n4s;KfyHj*#nP?+OX8-'
    'b;I|=a`Yia8ycF_V49lS3NNf&nrptds{}Eg25DJoHAlrD8`QrV^6mC*3(&<<@7p!SwlJpDk&Bc>sSB@EFY|FICp2oJ9HEpD{'
    'hlKD)bprD}Vt!+kD_uJObQc$;cqv(mtHS%W1Obnk0w4K`|=hNIM62;zJp%k@&EC2_w!_)ReVHc;;!ZhmlM5q!M9jA@#|cV<L'
    'wS(u^04#0po#-VpaG>xZ11{4zQl3lIS>T|rq2ht9Te^PhUurtg?uOk@w^PTUClyo7Ao;B7qcRP``o!bA7Uu#o8=jm^2cr>`a'
    '+@}9dYxoqaLmLol(WYg)ekDnsGFdW*L206GUD!tn-I!7B44-UuS6kF7v$sE4CbkC}S;+No=4TJU`NtTGIX=LTtCteTfUe#l@'
    'Qa#;i?mxVu0tPYqz(z>~sBxe_U^eSXV+t#Sw7oUWEdDRQkxBBo2aI0-U}{kv9+(Eqp0E_O?kbUv*ff|-XUUbtTaKWX&m1WP>'
    'H0`1su!@@yl8C|pj-^V?lWP}8nkX!Ux96<B}shHhaI6<T9);vRS!qH{)jql{oZR%bP}I2>bomX+&Pg;%!x@JAOZ>os+O2VY|'
    'v+dv#gE_Z<zO-+~1Z@VI5)QTC&a#YulNXYfUvE$JA(lOH2z8FeX?!3w}+$i7~WD)V)js|AZj;-tLp+UN%n27yb>`@lkpZbY&'
    '+MWj%k3E@VRwl?K>f{5+idECGpq-&wK<Iq=3JLA3=uu!PKVG8E8-h{C9EMK*(r=x{xG;&8^zR57QQpCwp}hXvHAxDJu(V))d'
    'Fopab;)Fy2F5zakF^0Un08@lqlP9c8BgoOCdzE>8RmE0vq9x1JRi6=C0!8tV-7zFkF+Wk$@0te7t{K)GJ*pG3K=r}PdX|29g'
    'FvY7!JienfJt`YrmU2JHH3x1J%|sX9GopG}nJVE~vd6m|Qiw(Thd1NC7)AVukHmHaye0jEjhqB`^8Ue(hmvy#rUw;^fIYdM?'
    'sG%tpLHj_3Wnf!CCH3!cqZ6$xlt(W6k-sE>a4?S8xD|SP5s9l6!@@3;ZUs6KQ3Qo*n1+t?{5A}nC{meYX3NK&XI;k$TBebH$'
    '+PO$b(P9J4`()dTn8<DCiq3m3YV4Z&Vnf?^}QlvrXeS>K{K9zhz!2p<wDkbpH;?Bbfk7KR@;$VRBv2n$!d4b_y2a4>|$Z3*;'
    'Ta=PeY{s!*aR*S^c4M<q!ywr~hk%iEc<`o_*FR^A#*uJd%7bl&(!vwMz8QKJICgJi%V^gI4AVzPfd6-R{?O2=<u)9uX=Rh6k'
    '0u0Evr-l}mvtU;q(%++L?taVt4194Di9n60CkaC@X((N*7D|;nn2m<DeWA!|&lwTl7ULs@~8?@svrG&0Zjor76X=_%}y`}j|'
    'tZ5oArw7MruUG=^MYU{C%Y*Ux@;P61!gZX$C44=}^?`x@kZr9I$MtR5B~xJc3YB*~0i4TkKClpBs!kjp(G^LH&7aAdlBb~&l'
    '?(z7>PMEj6<PNU_VBJ2nJ@a%*&}^9{OIu3QLdA5-edbZhI4221!AQT@Ob*+U9gx3J|$PL0o0PpuPC2mnRLc@@b(8ABzR0a2I'
    'D|E5GdkL1lpzOnLCArV~%QiwI+PFNPh!0G|Y4J`YI%;CphOSpgSuUw#DWoem7YEL(mXgw$^U#v<@{6ZjB5h5Z^F9ZO`OtMf|'
    'JY;*G#aW3_hGevpr#w*+W-ZccU2EW8=ClJ;;)n0G3hJ!5=X%k~;w|HOL{GIhEp-r19<Aa@_vrC|apxf4kHq76P>vL7Jr;)nd'
    'tnc&XDyQ76UW$LLBXmaOq){W$xtJD=ntUnD04r$ly?eU461_>^Qr#$B3uaoI}QQ4SSngUOC!WBl|yit|CaG37jDp&P?WZ3we'
    '3$(zqSf0d|%o01KuU9UMPv(uL82N~8%Fgkqa)f&sp+3`GEsn***oGn38N-*$b&%gDQ9KXFE`p75BNwTNmYGH2U{)i6IR3{D%'
    'YorTsERiM8~*_jHs~+K?}DETy<J>4YMok?11kK>2i?wvWXCBy(t5pkVFvErr^E1ZKd6DOb!<Y@;XV}%Jvb4^<$?f9;2*9YDD'
    'Q#CJj-Sc1xYA`&s@@&7SE1n>sUR_X4aLdZhx8-A`g?A3TT#o=**AfvMN3nb7~-ro**&cyl)&OlHT5I^@NRx9g#JP+lL|MOr!'
    '(aRBT%nvVStctmIi=aVI7sUkpo8UmvT46bHxZsWSOqH2f*tz@?9OG?n9dxq<8LxzyT-5CF)c3!B<~9d*zx$rr}S|HGSBI^@X'
    'r3Cw|9Cn#%>T}z)z4oibzg*(27*!;<-y#!%27w)4gkxWJ6)*z^tlxA6s78c+Rvgtc=fQNO%h2W$|G332ErT;loXlXlr<G@fK'
    'd%KDcpVmr+aVH5dt3TyYYFRTvwnB<ZfWUgQ^0qk?SHM%<6wqqoMaEX8<ZXUvd`<x6QaijIuR4pjn3!0uJ;`s#`4hIi-&LW)0'
    '+B_;EE1eTcr0i)y8M9?MGPf<T`t(c&zFaz+l0nQLGU6;0n{>bBUKUIp<W*7@j5G>Ix(V0rprEo4Hqse?9gFO4fahwFyOeE23'
    'tHzGKp5+h+dgl6J)LLgt0P0yQNP487)M4A3A)3PT%V5fNR~kOPROA>g8k*n+)hD0(oqGjtXsbEm0|G*PL|0#~7M|NbfT(A4e'
    '{^j;>NS>}ze24->qqwvuKLKfnhehzYkjWWrqdAsqu4KpLgRU&_V#4KPKqsXW6d$6hcB%~L$ZcZ0D(sokIn0Z=!h;#O?`vk&%'
    'J`S7P_b#@Z-Ezrsus4&z~!0RzvFbg!L($(pU#WZ<~_#Mcq2kbhQx-bMbz}S6B{j;DsDTvvhi+YK8(Gsz`wTDer_7*HY=Soob'
    '(x&@r@EFBfTx4mOq`{*!#e~xt!sGi>{KtS}M+$-O%chVaSdS<&&FEydwR)i9mnji=xJKcg$ZoN|XP>OhKJxgCGD+3RPAR78t'
    'GRTrEWm948UFeXb;qyRAbCC}uTRW)q+66(GEmWk(Cb`5ww+DP_kptbTFUbV8bk|M^k><>u(^1%DC9%$f)WgtCA>!lZ80ca`0'
    ';K6Q5ZvBi|-S7-*NtCJF_Wh>%;2m+?9PWmbb|WDR@*<K3Aut*O>71X)af^kUs@6N!?2my?9An``3D-_X0O8nPXGOIZ?xg0o~'
    '0ap3(6tgL9u&|MD*;f;c&6N1QQY^Os<mSEU+xZT|uus0pn>>Szt2w6G-TYA05}C>Zx04?PpFo_Q)Dj_b(w0TeSX1CUYC(AcK'
    '_aps*9kG#WCb&Ov+MXX}f%w=u>;RtnY#Q!EJVhv8a@(AgE1hm5)q9a2tlmyl7G;(L*kqSdcN^GQ3l^VlI1|rQI3Xsu;`(Yu@'
    '{feBC6HO%;if9JB?DrS|sOy!i1=6pi$|1rp5!z(~$q7{V(GUam<L*%}>FAo8?j>-Mz-F{RASo+Gma)%8E|P)M=GV#Lgja?Q<'
    '*FMpEfV7d?oHCyzo3bP6k-S@|1omFfR2VD=x%UD!7lLB*)!X`XqDytvrG`2vSAJ$L~bo-y~NOtN+IcdR*nVu+@!4q8Ez8!lE'
    '5LFpr@L^6{oalQW5;enBuI&LfTQL-1Mx0y<dLR=MQrsiS$f1Ns1sKrG&ZwPu$eoJH5I#7uGQwGn5nJ<wp#Is+YHdY_eLUeT&'
    '{y1+J`E-E+N%cV4yoa3!9MFDaKYtZ*zHx&J1wixU9snMIR8*}d1mU(?*a@>%S}GVI3lkX5Mqu{dfbxHE}*C_K-ScLy9}P~9R'
    'qn>990;R_-5jHiBqqd$fV1j|rG&#!+5jwC;lM0PWtM>Q$h8P5?KIdV42V~kVCIZKc!ceuS24VsBXD|ow?+Z1aR%Ubp2i}^~T'
    'jvH&Q`ZfO}D*z%3UE^MN3wn$z8k2Ck1|Mh5X!pj_#!2Hmuv?crVgH(ppoyH2zcc$^NtuxFu-4Sxx$3lk9~<UR3_>u}2pJ?P-'
    '2-9y{RIIjA7i^JRHS0FuLPD|+#c+Zp%)d81~FpRluoyWZshQq0VSZ$uMeP+T_qfIPbo0&wMFb+@VH&z+@1c3oPO6PGC`_k3$'
    'I)fD&h7T+F8v14E6NE1>iy`CE{Mu_RKxyM&Dk%{AOf3AYKc5RGHsR%mbgM)`H_fU64;K&t2;lO}+jLmbnl6A~q8cH&K(Qmsl'
    'TAyb~5*$wr&@q#HY7>TsuqMUhsq|Bet1o0w%8q6^kae*${<)Pm9nP6K}<6x(07!aLtnee=;Aci0V#B9&XBEeXe<xH!K>mr-x'
    'mmCn~t(D4`4-gOxbbiropf?cb0=c8nS4UfIq@avrd)aY|G)9#b1id>mzuSdNCvcxhh&}Bi@ijcCAJSj50sr|zYOaN@~Rq{p-'
    'x)=T$S3~ePa`eX9F`MKh`fVju+5&HS9CJK0S*xT<C_b9P3Ea}+i8$oadpkJ{(lUNV{(fdSPEc%CB~HMNkIpwQ!Skw_GT+e3R'
    '!FgI5%gl0$7V(O9#N11==#^OJ6$g{$DT|RO+Hx^Wt9{Zckj9(^7G-cD>d<@5#(5X-?bFXtuGoW<OS1tpSbq#b8g^_HmxzJU{'
    'Q&xb4kxS?wbo)!n83jXJ*0#r3ExZJ;IB?z?6J4&f5rOt%dccgkf5K&=$bZx)vs_n_H9hz6K0nM+SCaQY4b8qSS|uEUGZpk43'
    '@Ejhb`ax=keJw6Y(NEp&qT#3Y)9vO$P;z0E^J7r}SjLw(%8uT)?i;gd}pnx6`laWv3~2ugUgH?e;5iscp~j8GD!djbaz0N$p'
    'fg5|ynn$9-UvRQ@X`CEnlPVnVbXIn@Rj+jiYCQ)o}58`rUMp^pq3C^GCLxDBLAfO_P^h#@6C0U@?8Q1@Egh+ES;<+|Ksa+({'
    'tPqQmI5abS)nm)=kV-d)t<rS$J5g<D77R4Gw|VoKkn3Szj2LyI^5HDe>JE!ynxw5L&K?IFT)PGv&;ieDBI&2nWafjOWJ8@xG'
    '0%lTC20IS+<#_sNnrNQ7O<MFpe;m2a#<%~8sREm0@OTfUR}LuO0VxzvhmHJ=`57<pUIbxet;AI&{J+=gK89udVP4=MBGHqgN'
    '`85X1H5?KtX#!=%V1x#v_crw-M0<-C`@$c(!LR8-{u(q<8iBy5;Z|HUH*cc$!%O8P||;usYG4j(UvF`17KRaG&OFd%x?W81G'
    '|p)BMJcHQ`wok*D~>m4e7BGr#^WdO=vk;8Y)Wzd`(I0|#O=jnZShR6&nL_E3u_*5=J8zI&G3T8AjDhyBQ3*E;LlRsCsY)teA'
    '8S<)dk2tkJeTNEi<U79OtrzBEe$`11;yO$I2(gTri++xpFuk8dy#x7pa3OACS%GIRWr>ATF{f-BdHd7}1l)ZVs@!*4J1?dBo'
    '0fHdbLi9=uD{S-f+3efBEhl2Qw6CJNAa0_On{GXvZ#Ouko6ayOm^iqZGUl7;7?<v}^=}huFE2bLdvv*_MSBTy4Dys6@a3TW$'
    '7@#5whmjOfbeJ0ro!{+CL!GRKYQx41D2@mTjFs9GyQ^`)T=e>T%nCj6BYf)&4uUd&GjZyQn0v?Z<Di1i<4xef;_4E&py3F*7'
    'DX1@_o6^Hniru`7-Fbn8G}F1LP$~1MBk08B+tw{&{ltGp4cceu*mIfcj%ooI?Xj4SiR;@nbivL?}|HI^0z^nZ0On{rLFnhue'
    't9vA=l9SM(^pc?p_lI&_9S-pKh*OgQZ;r2#5vGjeA7Vo{p|@|CVJ`qT3nPaOkYFshvlMC9j&y1btPRgwVx$cv1b>T?7TQYKG'
    '-ec<3ji56dIWI~1F<^J935k@U<##LoKj?bEW@_=_g(RVFvvZJUAi?Q%gDHgKfy=*t(4cICBdPT7G1`t@Qova7siD?<Yk5s8q'
    'K85sc<+e=NC;}t(<5RPLH(j#$14GxK4R}7CdrhFV?2RAW9c#03c(6HC-n^0uH#K{WTQJodd_!-$VCN8SkQKV_ohtwzj(*JbF'
    'q$0S6)On!OLAcN2MvEPMz|cGW4X~|*&N(ciCGb~-<oqns>2@0*KDN7h!48RbgLT0uK<HuzXE!+yVKD_1{rb1FCNJ;wMCzC#r'
    'sDsktxk>7?~+}Tz}d3*E;;7Dsg0vhyME`(E;?9K6}*t0iTohO_aT(_Ae?QY;lHOrC?5`tVw%*^qVny`R#$Qi0?^kPM~X|#|='
    'HtY(@OudVu0xKXa77DzNz}dyJ4|3Sz2+4`-iJaYAG;E-GmYe7)QOP!={$5T^Zu@i{EiD3uJ;Ex%j&UIKC)xXZi0%IuYe)#9+'
    '3TE6a&qdT~QRT#8cLoNEk<ogATtK@)PC@nx6PhwoC$FlKQJjPJWb$$HQo3H44ORT$fgJETJ9vqwFx(K%Fm$!m8J{pc`1K{5Z'
    '-uLq3liiC-QLtih+0x@!`U$hHLOG`i)Z4G&807P)JKaI8F*OdfKBoGo&sd=g46>+q#xVhtyVD*9Fc8ya0rqxr%uPEXw2E_m3'
    ')Hj0u%keKfGBMV2tSie0@obx5J|}=uB0c#(NO>vUus5R;V`hKRiS_R%}h0ktvV%qm%i2oeISUGdTGWk@|oaH3x4=Yhh^ajc^'
    'G>!sSYhB^-AWb$c6;*m09U`gcI@aK>_hcUcQ30z*)I&_J=X#lZ4Y7T`U3=MA@8lM@aU&xD$?+96b*RHDwkK)7mfPqdC@hlLO'
    '5KA1TeYKn%a63Vgs4m<l}b*EB@;calDLXV|qHoFzzs4%sL)JI>IPK}cx&8}IV&rRq;eYArMh^)&HpIqa!rvvtd;w-@tKWvc='
    'a!&tC{rZDY}ig)Iy_pO9XHG$F9op(VRN>{m>SQ+q2%8m?^yNDJ%FMzWm&P>8EoA9zhDOb8ZlVoT?2m}_~iD4ItP`RRz?;v4y'
    ')A!b4fv!MomxuriRwn!Y2$7>q+=ej^Mr{$5vqh;J?&^;fbs44|Of2gnVuiSI=Xy%{LQ|U)>)mM{jq5&hMsl@4{vQ+Gs@$e_t'
    'A*Yz+%cy}NNi-3H{5bL9CLk{?9U*OrFW&0^F98Yy|*N(?6E}?Bg!*2XsT{7@N>^dDL{Z0I<N5bT%5K?k9b&EQ_dEs`<!PV^O'
    'BM~Uv@Z@-%m#U0#Q4bE>|55A6tU2?#$whz5m0&W1^m0r$=9YW<}vfPU>pz9Wr@nD{Y=nhWu&-xRlBZY7d5!Rpn;S>ZTsltIs'
    'hW<xgjr&$>2C?z$TQ^nxYpI2fo^a6V=<D+<a6j_z|pLEv4|7K5hmz@uhV@R@~K^IIt5%_py-SEaK5$2=IWsGO;A0t0)v%9W3'
    'EQdUZ>XHr*y$mvloe^8W>74Wl0a0dj5wrVQ}FB7|544n%Uv@}P5g?}B!%t!PT@H;FdsgOUGs)`UQ8;{i^V2dya;gw|2YK^|}'
    'gjy&Y;lJ0-B`(ZgM=aVtU$ehLxf9+tw{@AB=U9eZl|DfU(bYi0m<6sC>hVYb9Do(2wD?l%zyBb6-d51nnSt;{C4dDXBAcvvb'
    'rb2+>(;Y=k;v8mq_pw!A`8J1$qIP}dLL?m>w`xW1VSIGT3+l+NHT+iP3~Z~#Eo7I*uB3Gy*tYFKLFw3FQeh3{G$R@>!EUy#<'
    'R>>?W#=dCA)ZENhcZ@yCdw86c4y!hkY^Y+p0L_se;~(a8Otft-BXax+&Ra(lJCD;-<#~p)lgar8|0)j#8J>QC1A(zi-dFu=l'
    '=GA2n|IH(h&dP#iE=r-a%K+(*G}u+TS6@@v(nnbqQ7&sW*;Ean?W7!Dh8po4>`gHD^!mz_|QsJBcv$zsiI-T<R)1GV6QpbPU'
    '`OvJ;4j?l-0z`5v~?6d;iw2lq&#I?@m7~jq1cS#CoByx68ib7PR7d&N^v{(yn%EXJlO3<sznzjL$Qi&(P-mHRh4E$9$6rRxH'
    'ZBR}3e(PonxB1_@s`a94(W|_7!8|pck98c=H*BtP^!(^F?ssqh(!*kASB!)R(i!wD03gJ)BiiKfQ;dh8S>d30sGL-%28>r#i'
    '`g`5<i{rOZy0Lp`)Pmkq1Svyfh-;KQG(Ml{hXrzx(2y_o0jKdLMEMsAC;kR7xE$dI8^UT(Tz!f3rF>Z=>;c8Dd!%CMmKHyVF'
    '7UGbA-J%=d<eqhy?Iv+m)YFhV{|)kM^*Ku*zq<1Iv54c;cRXmmgD#K$|!k#B<8<FsVF2UHf5Na<shdrEz8(NY7&0bZK9Jj{z'
    'A`SZ>1L@_uh+d5K=A#c{@B&|1owcpKl&yLLgxGB;4p3hZmt<_5DtEL3Xqzdb_KP|}gQLgFA34OTDVay5SA<!TsECDQQPi37F'
    '9U%}!RAjC!V!zbJ=q?v)H<#7VehBxcJ@sp0qI(G~j9KqYy$1$%GT&%&p+!}4?w`AjbhXCUX!SzED+iu2eOfZKPt9H{+VI;p-'
    'KSAjdRM8?AMS10xt=TqiE$a;!%mG>9<osEAvngF@x~{k$XlW$dv;TxKBTII>hWZSr@Q)~J*#H0l>}3PEi-V%A00Fl)!9f53q'
    'SR7VvBYQl0ssI200dcD'
)
DATA['rays'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;3)(Kq+I|#f`9=c><N$l9uQtyO};l(u;mvugGNS<no#&pk|t~11mnOWvx`8sU|7^-i'
    '5+5~7(4HBv!olg>(o!vtLIW7AE&h<Pev5ocfjI!gvO?`6AFC4XpWF)EN-8)fc<zIWBk6K3K<VvRj~zmXzUX)@)YHovO^@;UQ'
    'AS*rD`Pje(-A8{xcM5T5|Z~fSP!Ge{`~1j3`!BT!(di9F+lAp4}fTwjJWc&%)t)SI{r89%zsRSqPZ5`s_HQ*P^X@J97T3H7-'
    'a33eI^vNH4%A6rIeCl>qTNc~gHArmmwrJ)~_^g6>_B?a;D{ww)e-Tw4RY{VRSiiR8-tp?e%W451HB6mjtN5kyBOK^y_Tr8ub'
    '3hx!eGD(>6diTD=8Yj7k(3rNI+syQf?msq)wb*CdJ&gDpdGC*?tHKiHYvrN5uLoJX|=Y?$dX3TXT@=+ViKz8E~HRR{3uA+{L'
    '55MBO<+i|(UVZoUj$AguP}_)Ww{jRcGoqy&i)J3}^LDngqA*FD5$aSehQ{_U5Q*EfDr~*uNv<BD@)<@~u`jgflN!(iLrl3oO'
    'jivi2LB}gvZnJRy^zl<<wDQ@5|4yBUl4Qm4aUE`r0l@FYCh;;%y_n_e!sFH>BRzOFQ?lS75B}|l#_;|@>K(33lCI40sDH8we'
    '=@e<B%v9y~Cr1{(Vo?l<D_pTw-oCexYQ8X6A1jl%5}&qEmKJw2blQvX>piD}Kvy`;Ii9pqO+sj`!4GKpzHOzz4Bv2l!!q^oT'
    '(bjDiNz^%92~ild^b`;VS%dDj48NgIHa)-p5;m_gfn-MSu}qhwpA7IN`60#3D*P6z9y0n{0m5gf}zW;UEFP31JR+<nr-UI@2'
    'UEMq2sM}3*~dWXZmG2!jM)A-!Qc($VbS+FEuN`JeC4!dMHUQI0)=4t6WzMacga;9G|KJ8UPP0`*6alS@q9O>N7@yf{pKRPWv'
    'diU>MT!Fj4|FKX{A>+PA*g5ee4icG}pr8mPSBhAxbrN7uFdzqG<dO5l;_Q^mC!+mZ2$211c(zunFH+&=SHj5iorahAsPB#38'
    '2C(G5jB*NL9dNCjK+|ltrpJy^<m>|WUKUQ{%M{#PPUr$U)aG;W`VMFo-heraG?|b0q5Me=RT%ml0~Ud_O~NfZ!96oTg+57J`'
    'N97gQex)e;r)33v@r{u!C$jZ3jfFvOh#8ug@Md8D(C?!T02}GiL+DD)fMJm3H4C;$zVV(;4($kBOP>S)>C^C^|pquz~_nRyt'
    '8l{zAwz@dU)BjJcw1d47KwJnQ4HAJ8|LO+tj{#qV@Mt7inj+8U}{GU*OqJjn}Gl`h1`W=)WwYe$UbvyhYHx<cP2o2$PTXW|n'
    '0=kukPa<K|qRNXp!lzwf^wRZ`4^@_E71)mrid8XSE_Cr@xKA?`oYp#_s*QYy*e2B?1vDT>NCpP(dt0Pq_6c2MbgaAJ0a2P;*'
    'v7;>@R18Xmf*bOQmI(jB!E&%fx3_z|^R~mHgWKR&907vpD6NUn-lYNp*qCmgHjc||xu1q>NJ~MLJ=?j8F4Jet@Szve)vT|<K'
    '~1p$1D#hg)O%Ykpub*QbzU-w6j_3BxE)$;B;NWI0kYPw;?+#2Dz5e{Vgp>|1?wc0*t#pPeKUJne)(g?)5j(n;)4y%WGjhkZS'
    'kyt$u0k~z$RP^h>a$!uAM1qPNXlg5Vv$Q&VpGgLc|wQCni@NQ}XK*1V1886|?WOWdPLX3{xZKC{2|+`A3y>`5@3OcR&Kcm@s'
    '<r)`6fcwsc!B(<$fNUBeS@^<5MYlAxgE!_lRnYdJS4aNA|m++|zXoP${juhba+wr2c@LNNZqtfa0{;z)~~+@;8Wqe_C@ris~'
    '5DFIFv!7Q&Qjm9^<zQw2}%mbN3`@TSK>h;e^IvM)`1I`gk1Ri|5>dh_rs{C2dTqn1WA^G(Npc|k3bwExQ_BT$DjxHWq=QB_q'
    'Zqu9PT8YV)-J6*|kl{PNlC3YH{EabA1pnB^%p_;`k|fR%;ofr|3qFlaCH-Cpqfi(vthZy3dU}e30aftMQFpxD5MC>y6O;o-s'
    '%MMGd(+63`G0fe_?s!$v-GLBn!&E-S)oF<nGP!Hz});5eb6NMh5V-t9ZF3hQsBh4{gXf6+uKoV$)`_o{+G4F?j*Yg6UgNZ5q'
    ')@s|2-1DLz!a~Bv%S*AoqzKYy^gQ%NGu42@XvSKN5@2um#O=%eVjl>ks^CPP|^y00F=ag;D?j53-V<vBYQl0ssI200dcD'
)
DATA['witness'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;0gi*eO&-Of`AtsDUHeI;p8wwIan0n7Y!EHY*Uvn(^fH^kLDQr`m}b^z-XWMa#Ram4'
    'AEDu$qhs{x}3Qonz&=2N`jUk0+bssZXIueQOEaR(YzM@l=3-I(tc%K4*erjO<|Jev1nzEi$wo%_%u`2-zCk@(yIDBGK;IGa1'
    'TMtBzNV%O;9PA;uGk*KhOa{lQD35>nP9d7IEVR<tHz6b&H7*l)lMLQ4bkTHqn_Mz-?Wm+7;W`39ncCDjJ1PYyzBoG-9lvh8~'
    'm_s{Ew>#RQm~u_hw5N0-b#wbz)%ocoPz#);%?!q4l8J;lMe-FzA;7-AHr1lMcedP0k4;z)wr+;pv{pfI2t6&g)dLFSFuH#dt'
    'Qr5;VZ*fI*@xy=t2u*B-S*0nA*@Im){U}b`co1-*%1x9VujRs&{0$C{xnR+w{8Y|Y_^?#GRYRch3rsoE-5#diSfGh9<M4V^z'
    'Dw971W9{C%{;YietjPVYW-lyIIDk0HomS}{3RBObKxHkee(=>!{2Bqp$>CJThJ=B^<`DU#rFu_h|EGN8ohc+ds`Kj#Kq4E%h'
    '9*ocf7}KGsP7&G#TX!fsLQC4Kqk>16QOrC+bpw^UvTyyky=|th>)3pj%Mw$@m3627pvkeQ)w+=D4Z8GI;a>jCZN10slb|s?O'
    '0i&MMuRH3P%;E`Whb2#an3;e`nHNjD*6+>i=I7Nti&+z@8v$ZyNlDuqbDh$W4C{rr4^H?2RJ4bO=UUs3QK?HfmsUWER-Yb*n'
    'c=4X>%~U}NYel%ant*~?IYi?r562cn|3t!pHN9O@>pk160_6;mx%IIx1XToU?yBKr>>!HQ<h$`eJ9$o4Z!0kX}k$;H*5r%$N'
    '3AwTv>`BtS_IGx5hYtt*xy~lOPXUXL%yu2p?l;4C~lW&IG!d^)k3Y@Pakt$13OMg`X8U4vPt>;WT$*T)71m%FK5y?;l$l=sz'
    'V>SW#gf2TDpcjPmUG|g$TL`$;%myToe;6RSGx{gyiNs~m=+?%XQr;cyT58R(^LwMX8goGpgo0~D1kil_w>P0=Zrz9Du(F;wn'
    '|g$t_D?Q32i$=lWzwoW%2K+kq}%Z-)PAWfjdn2O0aLNq7&2MT5gqY~mBm0Fmo1yjOr;DiR!x^~b)Q)Iac(LiiHa1`F@H>q3G'
    'y!B00000XsWtb7K?6V00Ef?gA@P&KV9FivBYQl0ssI200dcD'
)
DATA['seven'] = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;j`$Fx?KQ0h=Ln25cnssV!B2mXMq;3+)+{v%aB16K=77XlG-5De112dnGchw9WjCqk'
    'T#oHBi!{Xcbq#umd>j)R+vaBk1I3GWWio=X=FW0o!X>_d#7S#gqR2v62i=xJ4D6*Q6aGJV(34cK<oCGa3-q)l(;AO4KCvxz0'
    'Tfqs^S(7sfvBt^}vlRHC^tQpr&L_kF@SWLx`Ge&{$;`q0M91gn*-4q>>htFQFepZ5-Hbk5)d)d+!-zq?^+8^P5x&qrUEc5O-'
    '&IJ*_DB6O@|u{Gx_Kmp0``XGbQBu0BOdCR?A===;Rv{fSmT%5n&LJx?+}454Hp+rkv=l345vYvWcyGBIb*9jC!c<{5*$OMIn'
    'oxFbmE=D%~(qC3CZ$X-FHBB88&@|VzQe2#i*51Ys>AUdWcceuE}wJ3w){<XR5xC92mJ-nr=Yvu9#Vbj`49)cNT7VMr3yG_?+'
    '`UD{lR|qP!6|BSEhQsIqUlui^SF*{8dYqT*Z>`7M5LdffNnm&~)~?5cUgK6I)4@MMqem)f8xfBYvRwuQ_BHM!6d0QUFwKhvX'
    'WvVwsuFF4zvA{DE`)oMli;SA2tmS?-ux7387P*@Wjz+;6)~Lw56c)^4`@C<98>-QzpKg%a)nUe$<XCu&NmevGJ&usls>s#W)'
    'baKe}QIYMDl<qcaqlS+GP(eu4!C{2o8Pm(Y@z!udwo9%!^fK-jJdv6ckI|?_FN6YzzWt)~iyCF}D803L2|A|76?i+)Vr5=Xi'
    '#;%Anh=^V^W*m4dWMAjgmn;R6>>%6JDxoV%RJ#_9vL%=H@fAdDt&V|?ffT&A}R^{j{ui8FPXTJlQ*jKtJn?>}G!02&*eotzj'
    'Q+s5T2NQ86YdfCNho+!tzM^U>;a}(0+NR2Q=o-A=ajT8Jv?*a02Vg^~M6RyE(?vnq{1}HP4m36RE;YSILU=j_T2gR0GR(|xM'
    '1bv&z=0UGO_!4`I-op<J89tF%|ESWmWv8A<+?7P7yl4pYD%037QD&5_6rM4lIVA{pA9}6|+p@BoNyY(dqLA`+8X}gk=9Jq@V'
    '&0xB(+V;QE!&Ui$6MUWty#rG<8sxE6VA=Qk}uG+gz0+{{dt{GEwm|*@|Fun!^!ltywzoU!}*r0b<TOA@9M;fP8bpw16U^8ve'
    'rfKIX$!Oev#++v|C;OKqTn#U(k8b&1=)QHOF_5%SkYE@b(Rm3_Xmua>|UOw;FCH{aUEL685{%ueeBszO_Aim}x@Rr>IKj=CL'
    'x^>z+ru<7!;%5>QsmQr4h-p^3B#e0sH(QWMn_2?nlpXmHJBq3mx1x5w-XP=&%d)8Gm;B~SGJoKC7KkQhH9K<Q@tHuT)=tm!V'
    'hVD$<yybBIiL-e}tR8k*#*a=uP4N@stWsrYKHPYK_13mg&q$ouwd^6^(A?R*L+3lolB?Mpk9X&Wxa|*9seMhB37qyUx0#jm='
    '4DVkit#5Eu;mO~Z$;{I~45&*K)gYM+NgV9KWQa+O{JB?kTGixv6vS;XoVN8r>$MUzSwY20X*wqk5XHgm*W4{7{|lp-7p6Ar<'
    'Xcvaq`L2AU>==yQ2N|KN{tY$tbOASD$>?(wwMqM?E|n2dG{GC;UYvB3Kj;%9q015*Lv)FEFSSC7=>v}GK~yUu<{xGMo|@+8+'
    'acJ9}AzaRu-j(;g|t<!q~-I3SzV}vCtTd#PPUDKbGVoP|jV^Gt7puUU3lt)rUm?O1*GkRUIEx#+A8?A0g`d9C3Nf70JT{7;#'
    '<=a)?Yoi?yK?xh!<fW?D?29K}k>H995!w=%s>K>bu;{#d_)g~LmhLDf2^Q0<>Z+RZTCk+a_1ozcGj1B-WkE6Ng%qe;GoDq$Q'
    'nRnR5cFjn=H5-9Xt_-ZuzJL$w|fFtS>HNUA{n(;nUa3MxUJpJR-=K^Z$OC7Q3@W#yCE|4&u>CavT6o}`}pHujeYUg0nz~Zd3'
    '5%+^>V5Me!WJA?jU}{$p2&9y#_5S>BfZFzkpeD5P>!sY0z7+5rMkqQQ7`H_&H%k=+IJ?zSDC~xi1~D4x71c4Q<L-jB$l8o?d'
    'bk*xE6>ip%u8o5XpilnY0Az&@SBqa_<va#Z(XT}Zz~5RWAd(iUj9+77ccYzdr$7?M*$awBacFwrdhu*hR9MUBgs&4-6_)aod'
    'Xj4rPYt)PF$U8uY|zlioU8PI<J;s$SOtCB#v1=h;{{%<`3+~b|<ox3|gtCu}CdjDhcgJbPU91ds(@q9O=wX7ciqq9WtFaFek'
    'X+uH4k$2b$Ev!!ITU*KQm_@v`4twbxmAB9&=*t0&lIExAqll*)&%RttRVS|HaskQKL?wk%()%DjG>B!A;QO^A008VtQ$-|-q'
    'S3_e?W(5Qx}q6UX@t-7PGk1XMvc}M3UzNw8y<9&cjl8J`JZ2-uobAp5^qsXzjBO6FS`tN%nraL;@R&x*En|1zXn(o`1nrPf+'
    '&<6P<kj{?(kd?NA9}cImF-{HL!d;{(pOJt1b|mQ9q+M@GMg4;R8RtFq9{iKMf%nI5Z~g<{7W`{_ma+llGoO+_)f!I`svueWS'
    'ym|TKtjTrptljZeHQ#zgRbh)#C33Su?-W=+7(qRHOt}i>PMWpz`v7r+}6}NzNb(Jq*<NrB+j6E<NoC*m=nm~;ipqmIof^4gz'
    '`dA2_5jPo&0{A9qgzbnRNqu$Yt^+BI+}<$LtaAM(Ik>GBbYz=`u1Jj1M1G`nyCX!BRKgEUsgev_s9j2~wEQm=X<#f47~9+C4'
    'v=vhRVZc*Oktmt=R(sY>f=vDk3TDlvR271tFEYwO%}-$ku5Ib<Zhy<m~FmEM7VqV>IA$K(oRJJ@E_LT2y69|et=S`X@T?_jB'
    '4V~Mw8;MG#0hdY~!=%6v=dfAQ=fX><$!g-;MdG!k{gScT)E$PJ+YxIUWLI}tke#dl!lqUY0f_jBE_CFZ|1`Hv%Ct$$5e^_Rx'
    'hoDx2g=8mX&1@Mh%X69kcF+1nSO!hw8a%-%d<wT#_C^s{MgtV11xC3k%`pPY?I^9ISFZgFE!v~UOx_CMpKYgtXp=pBwE$TYi'
    '}=7A!bh~a-LSudJOVp>Q63Av_ZR1A@7hj)^;o!>$|gS)g~gGcPIG?V?BI&H+yVzF2b{ev*yVv8`QeIORN9LZ@0}=ptAW3jAY'
    '%|eKl7#0dq%!u7#jj|+_}FJf9@k!v%tU9VwTYE85M@N9c#^8HJODUk?90LY>e3<=A7%rmkT8Ma`?AGV=9lJWRoMKs~MioUoa'
    'ccKCM?&vVmxKps(vNA3b_jfiz-P5>I)Hy|zWI0xt;fJgR$bYAsqmX>~Fh1`kN8__tFiVShFQsZA1BXEq@RZ&(>p+kY;E%2-Y'
    '%WF$h7aGWDt%I)>i_2H;FE$7N;I6zQ=#M|98-~%6-WI?XQ&xp{d2%`IqypCw$Hz$MXUz+x4UA6?36W`LOXS;M2%p2?#MB$Ot'
    '%E#heI8<ix<)lE=FOpvF$Gs+6kq$)AyTmMPPwL&N*W6yQ%!I5CbH`q}5~7w|6Rhj@?b2{Ocjk9UAd4Bdf7|OisoH0v6=N6I^'
    '}2RKYbA{8-{HPKyRr~mB&B~jeN({d1gZJ|i%Wud*H-fJ2dwu+$?>epHhg!Co{Uw;KUH=&W%2)>T?Hg@lp0&!5Ft^V<N)%YY!'
    '#ko&UhgBo6X18qa?EO^0ruOB0ed*5Vt>C>oA4eGpx@B(yM^E2A}-6(-1!SjPiI<Y<U90l@)TZ_M*aHIw*?}?eXc{kk{#wBX1'
    'geAIP#H7J=DrzpYY^4%Vkh7h?j9qC+7nB$jVYt0W&PnTPK3i6VqM?<0S)y9n0nLBSuDjg*3l0jXxLk<e``PoJ71ODqFTwfT$'
    'z#r6BcGe7lk{NHm_H`tTB!cBEPKa6AA{-Sk8H5c5&M6$l)Z>><><G6oJgp)j{-F_`fK4Afd3s4#()0x_86m}qk^-TpPiztBI'
    '^MVP$$rM{#_iq47A^^BYl<m0Mw@|f6*JGD@szrTcg%*|z=!M!6kH+XfSK`qT4QcJGUA|Y+@#7B+MXQeWjV?^zjB`O%<{t}%>'
    'U>pjI-PyLyJiaWL`8Xd&mkI5=O!U`cD)}!aN!n->&YE$tKnSv?!#aKZKr7a92MWV55gK8-qR<6=lLUx*xG=>FH>jh&(rfVfG'
    '|2V2AA&X^}?9mk>vyT<ADyOWi+z&jMo+;CQ6M_;3NAy;Z$;T8TjoTFOR}XvB*Y+qG+}RX8@6?Xd@Qg2mhROHe4vpdbQ#u*%>'
    'tMElDO0frZvLiX7(mg<2P~JiBbhNJ6xep%oNBBqA3{o@=^}Fvp>_MH>C|(2nkP>kC2S)LZF~S3KARN~)FS?ZA%gT(&NsPOft'
    'PwoXxV{m3YQQEvQb7GjqOMG-(>(i8kD*WXa~(Zoz!QPn@0woN8#IM@4A{)+{Cp?}bJrJTy|hVDoS7jZ1AJVO-st)A4o6T{38'
    '8RTYb0CS>{14ck$#!xvs4HZ%fPGxMRNf7hv1bzQmxQAc&U#qPC3~;m6)fpKv(dX62<M{l6=~jtxW;c|?Rv#8HW>a@&?w`Da{'
    'glW7w$B8>h@VKdcROFG(;`|StMFj}5v4?Oi<3L)YiV}EGz9UlDlci`TSH~n^~2KVadn#)30tNw>|ddvb%@qBH0+u`3UqfXWQ'
    '+>5ZfJka5T>ddxq3<9vvT~t0=p(hqZzi$J*tXhEIK5)@hP>JDg%c6R0t3A65nGY!Z=a;j=la-W5ivvmCcu{Os1%JTgZ#gWte'
    '(a^3To*jn%iWkx%W=bM6r<=S37`)(7-FmDR)|D2kH!nbn~E;hlVu<Kl4?4|EW~Td_?VT7OkHI~GdxAXK+KZZAfI=HSLCs)h%'
    'vqH+O9|42$lhoJQY)DsdTa?5yKqpJL|2hawTsdfBGU6t=8LFdQZ7zMijMg-Qw%oVoq4~9mC0_-ewNBOMKA!|7vTeN)u`j|tE'
    'Z1()?qt8tgef_~b?H%oJ&W@Ey#&lek1pB|=qzmSLAh2tu2VDb4)|-5lzu?2LY@bF#UCJ7(Q=KN^Mte_0wKW{9L^ACobIhP(t'
    'rrTj@HLOhMs*-eW=X;gUt-)t%p;>6(71BLmwK8-_#!qf<{v&UZR@xp>REvR@&J&>n~_?}eViK6Ga=3#FG?J~lJ0@&dG}?U@A'
    'W2|Oy6=potZKUPO<$9m0e;~R*uPOd@@0*2(lcZ;=PwMDL3Nx7Y%$y&m{f`{*8&~by~bpt<d~+@1nm|C4tblXGFeKi%hXr`p}'
    '&35E_tskWg(WwsfrfmC?>#gzE`U>A<bVB<))2r&@s^qmMhRjeMV{Q}_x6N#T>iCi`ZyqK>tLQs>(&<OL5ylvq}o2LLrRRL^%'
    'jI2+{{j{s()X(K}le^-&m=>1ZMrpPP0Ty&~_PTfyVN7bxy7XFxSJcru6op|^R?4#qzDWc8xQMZkEhgocxxRXy@TA^q$>9g&J'
    '5rpq779@!SeQ<v|nlI(!c8*SB1WT7|pS;P)fu{G^sg_93cj*|9c=fX8RKP3F?TpZfcP2j$eGPx$qJFfD1RS%V?_p3)ge|k8L'
    'q=S1vamQyETq~=|C8c+HZrpYFZdUIU>tXJ5`I`YT^-OX0~=IuoRiLODTqD&HVg$T9sPA(tZYKt>Mc(LKxce~>Q<l93_PG|nt'
    '5K`21<?H+<lmPORLi&)U=`s*O(^wvW_u?a{?4MXDpbr7RvN@GY55F_suy;f*OltJ*kv{o+mtxZ}wL8{29@{gH(gUNbGtQVA*'
    'FRZOX>L(Tla%5ekYe9!HG850jraZ@@xm%nx;$d&Wqr$fD}UN3O<k>dX_;<9+<(5Lt<)k21d?g9t|$29&86qCudWbWE4+=(aK'
    '5cDi}G_^^C6I$1m=?j!aNY`_1tdaan}x*O+kqs-L$k7@FLFn19{&DzlWEa>uH>Ukx6Ge_Fv-dpL65$;_f@p5Ul-6~O8`1~Kb'
    '$^Fqy#E{=suow+5LIvK#kqrVTcJIvfbB(vtg1T2KRuOMg!ZH=_^6J@wAD(_X8x^~jPE^1&nfNRAyoCh=SkFKBjBdQ^x%?>?q'
    'FkwG{JafwH&w_3!Ibq<vXFde4W_Q$IM^BAals)Z6!+^sN9Ot;H*VbJGt$s2%Bk8Gc<sBa**o(qYbCX@ioSJ2&+I^Xap5)Ub{'
    'JG!P(Zqj388TEF@b?oH(ytf<dhWUMOr4@dBrGGda!F0B#Jwn{}My1o=Q)ArjgMRh>t$oDMzV?KlU`{BK}{Xbd1nYKU;qU<Za'
    ')f$H{M&uhM!p6!7n)Ru7`mogYZ9*_kbCc7(l=`?N^brk$;ygQvb^TG$H<Dqt0zP*+aJmtdUg*RP{7#GRqeK`AMZRAUY@<d^|'
    '`QrewAnf!KcM-vzM(jv?kBcbqc)iV-J`zI3P=Ju(b&I=Jd&7u}PSHC+QCnrS!j;XN#1cTGKjd$PW(mxKtGr#V3C~lm4^7FR7'
    'MSYby_t&4~OST1|-By={k$V<4cmpxRF-(!gVf9Vr-r_UEwsd=6pE0TpQwQ@arCQ!)8I!7(cy?MS{yEa7S;^Uriq|aksFeKAY'
    'KqrA^B}jlrwt;4y<=39{|9(Pt%k?~Z_L@Z&j2X2EI+n4^<jn+t%Da_S?2;8HN@=oZ1?42uxV%v6%O3>EnpwmCMpC@vB6!~h-'
    '#4vgBAr6BWK&)J78Aw@}&!o(OSfmdN)-t13mdItF9)CY*a)_{Yq1$nKcF6h_q$mR@v_)XTz)p57ad@{>1(Pm(?Tc#i}+FUZ8'
    'A(l8k<C4}>`xu~!o3HK*r#>+tj@d8eD$J>-UH1=-)=reqS(XXH^TdX0zk_eq2mMi22~Rn<+%7Gb;vbke=z)|Xi#;5r+@L9%5'
    'E@w~^{{tt%c<$DG7^Rp<|PWrvtLtz!x#xiF)y)BuKEWQtiE;xa`(e;TYphGHp1Y7L<rfH3oifIT#4xk628@RsmNQ4ONe3&`s'
    'y<N72>gm@}q8`9f{cJ658u4@*kPf&Z|7q0Yq(FGipKgx8+i<pmd|&-_5fgTuSK!OhmZww3Yg!6iMueZjc#Eg)UN6ze)diUkd'
    '<{yYHtUcfB)dE$k=&3V2%?2X(5X<}`><U%>MBab;>hut<<l>wwv#b!tw=V6%ir<F@|bx*KfDImzG$@*@{|4X5`5K-nM7l2U~'
    '1X?EI0}!NQG=93M9w|PfHXgGVV8C2w@J<If(Z@;=)@9sqiEU{hZn0jnT0x&}y;?x~k!`$DMK_PbBV!vwM?D60!>IMD;+9dH}'
    'jD*qzdBW4{wd124B-8SVDp=zM|zKs~BD;lbZE-Q7uh!DG{)r$h5y_q5ow`b+#tgx*6YQS*K5!K3|IjNY9eaN!P9KL>CN@p-E'
    'u9Y|t;A<c*iPGZOsgd}b?e77HUxScjMg-iygZ0{;A1c6VZuP2ORW8UIMEh_hjt!p2k6qQtu8(=MC;m=|e&P3lVanrkmuNyNB'
    'AelHrxPr_ign-YYXInTOaK$RrvB<)Fn-t4*nv>d_R5R1bDMglS;$oV#231l+^W;rFU-;Mqeki4Ny?~4uV;Anj2h1bp%V{w`L'
    'iWzTdu8`rtQt&X{xkN}h!i``yaNss|JM-7VT|9*6q>c+G}99Re(c~c4enzfBdylHt*>6#NxZ|>@}XteC!*q{%vUHt^FT=ho@'
    'f7O+WE@#wUst#=(UN2?9Nj*X5K>u9EgJKh|q`AX_$pjm`Cu79`M6hD#%D7c@lBPD8X8hrKISWwxf5sT*ZPx8Kxa$Sm?x}PR='
    '^yA&Qo>sZNaoDe-XN4`dFL-FJL-GYPOhxj@a2uQW3)z(!MqT~7()nqH;9wst+t3$ZiMj_{drn9JP$AmvWfQFj56P;lwT1MU>'
    '<A%qG1UDVn>MCl=Z5D09#OGzCo`Ifq-1b9-L7Ns!sVbx-X@IeC@_i-KXp8A(;w&PXDD60=ZpH+2$l>0@lu4qrM4szhC>Db8R'
    'pGpiG1JgKgy{}qnv>LZhGeVnO^6ycarbAs?h}1P5dZ_5K=J~a}V`h$ItS4J%#eKdNc3GVyJ2L9vsW~hM8zb^PuNn?R?V=Y-9'
    'JS1fuRyF=7FQWTdIF<r5N^3F0eS<mIQmuUAnp9k5N{`E`f_b97~?$?!`jxNk-=E$%3<WiRbWlw**DwFbI25wUO>=;WObdUCQ'
    '6B2bgT|P2FU1C!MvCi`d}_}B0lXo&GkUS?w>fXCZR>??D~PTw9-kQG@Z)}iyoq30wY{2TmtZ6`-jUyH#(Ewvo_W!JdG-~`4Y'
    'N7R7GG;v^Zt7X^NvdM-tE$&3|#rHqAejU5x|u*W>LsQfNr7J0Xn^l`E=abqNhu*W4}@NhtC=ozui7cje>iGHkkAlYjhytvK3'
    '_;>;h}Yty!-kZz5<<Zg-K^>`}eN$8MO3IRDf4k91V=;u9KskD5)_nj96#@+nzyec_phRi&cYoq&Zj@|<FefqbfT~%2j_m*Hm'
    '5B0!xl?91~qaNZ+U(|d{o3~hE@aXnfP8Q^xYwE$ztCpf3tyfRnVI}c&F5J-7E4fd4I^c4X%|j%-h(mrR7MT(ewYOduJI6lwx'
    '${N0b=XjNdCG8-=+?l$tF4Px1x|-LaVrgjAm4k8y>MY{zTu60glx3(5^BJI*3kG}$_=m>lrcwXdowGU2--aj8K{3o9({Fk*b'
    'GIv8&9u~*nGZUc!efPRp;7ya@wNXyhsOCo)Lx9SO0`H8NoGtzPxd3`LG%?x};-RNa@X^QAv0*1(v$ZLKIKaISpkL3qCeH(y}'
    'gH3hlQVmDhLifNY4F|B`(pe-r2QQLBr2eT`FZVRzW4VIc8Im>IIcyw$u=L1Tz;4;Hp}!SdYl19$`|V0gD36z{>xyG%+(vTP&'
    '53m^5<F+(o9_Qk|WRB!4*k_A3T-+aiW8_2f0X94xtag6Ch{~C@wtKEd3coZH5u@Us6wSd-+ypYbmuz?3ZLgwYj{)o{c(8X@T'
    '-PqDvsLex!MXv{r&4fwgFkmzG+>HWNlT0)hqDD0B^3GpK5va`iv{-mZR;uGKl-W^1zyK3zAmvx;QR*t8J+pV831Xz53X5S*F'
    'T}`<N>*~s>Y(sL`Xq}zLeb0qYTz&0Qc!xwyZPxJ3iKtWu!Igw6679*)GxM;la@MSV02OSyTxQ`D#SS>`NK>0^C7V&JaQMyGI'
    'zlPm5Ov*LK(84rol-Zz*GzwEAMl6E<L|ZNLZfjF{ygJ@UFtku0o_#A{$<jv+9324?z4(@XoS#JaN}oKO$9qvq64p)qW<KH9o'
    'T4c2@L2s|lbPfcPTW+k)lqT|CTl9@CXp4CpZYBPP*j4k<AZ`)!8${e4U{bO$EW&KLPGYz8D2jL)%#16=&&H7raDGCye#Ht7Y'
    'ukq*~gE?JTOAuo!pG}F%N`&kOACkQ=@Grq)c=QmwfN9p0|5PgvzgNhQwyiyHmd|G`SBpori#=Yn!z7ML}3!b4Upju-l{8t;l'
    '*P`A?$W#QkkxziPc^h3NI~R{yiOW!_a_;+G6;cjAuw#tK4*s4W$9PzbKyd?yE5b<+EolRdI}lYC=m*g?*A`L|sH^tw3tYw&f'
    'A39Iy5KZ=aWb&Ns1<a+pV>rgR1TP$!&<?y@)=yLo=nxj%-ncAt>lFgpP5Kxlkge5er0>6<Qg;780W8<eQ1uG7!?ZL6CJw1Ce'
    '8(PKF3+#2e*Q)^D*u9;F@N=+-l6mx&Sk2o)!voG@SSd-O{YB0NFbzhk>L<6Wti+Sph*_%Tpb3vrh)@r~ZQWwac@X>>W&BhdN'
    '<Lbo2N8>=glPF}v~J9&jg=M(Rfy!l$a#GYkhn{3ZZUs`UOy8xWsuL$U;LG6J~~Zk`}^O-#A%Ix{<Ipq-fL9B_34E+SrunCQQ'
    'Vr&M(2Sbf{k(v`|uVxR=_7A%}VOlGLhMgdWG7~yq3=zKs(rMF~equ~rS-e<&Ov#CVfcOq)5t)~_5XinYKhawnXxJ%hnpW-E_'
    'sdy6yQn?)-lZ%U>k0LP(i;X6R(!c)(x!jQ31o@qbHtJvs*P*AE7Fh}!F$w|YPr~3`aws4z;VA@uRqzRG&lQ$lpp##%$~kUvX'
    'WZbDK4hlfg(RHXD7hAjrZq5>7LI@2qqTU5adC!_)LwF+&}I#FnaN3z&Q8qc+RlA2c>tY1b=l>)0v}icHkxx+&uW|w9_Jz6Xm'
    'VQJs0fl@bGl2(Jk}tWkHO($tHUMETN0{snA4kZru>ytIiVjGbFthCLG#Ooe2Pk-6eJQ3$;!%c;*ir@Q?olVs+$yoUf;VLM10'
    't@Ccv!f(j!el!6B48=~Sja5}EiG|I8P3Skg(!5&C{FF5Ir-1-ndow{*{3dVa_ZBP;C(8EmP)3GEz=LgUycXFX?iK5=uENSqJ'
    '>h5&ebVH0;TZmA&Kfr~c5cP?+G+j1;G6%xLj|2kF(e)e>O4RK4*xuVsXJuZq{_4KTOuVmfCnCr`TLnik8w{^kgj8(Ukwl9AJ'
    'k!YYgu+-N%rVI+^i4XQA-Esr@B0M>L^~y||<yYsA4D&+%?q+`4RlPOU>7E&XB5!xf&i3eYIQ1`vg-;TRK3{R~7_rw0zXJVoA'
    '~n?<#13SQ_M%xO`)qf-mL0;-kPQ;23)`*^V12w6dZ)3a7DO9Fy!*aX(`6_J26}K%96^>v^{KYYs<94wVm<i$spl@gJ_DBM5f'
    'xQ_vc~bV2e({v52V0J6Sw4v#^Ml_(^tjT&HoqgR8&^%6N{c_e|+Sf*mzx+C&wUIc1w~C!vXXlOE{I`XkAogqyd#pg#~Gc@58'
    'N_nEQ+}L<N#)C;n2fJ{+cNn-kO?$6KJB${8pWWW8PYssN{^C8m8TyLWd1oY1q+Wb`OcSeu3#rOi%oPbjC#=Y=xQ$zkDPn_5u'
    'lyBR=s_6{6lPJ`!sSYY7eQN`bp*uYMRII4Dg1?0dk8=my11}XN%=_b4nNzGF!iFR2b7%lgRu-s_e=yfA!;i$Y4Ks9wqWKO{|'
    '3k7|i1BRi*jD4(vg3MpKU|Wn@^V7V-An-~T@)EBknQmqdK}!QT=cu^v9qUwSsW_oshd<S~@mVp~DX9J!OyC`Yl4wwTGA_b?^'
    'GiAUNYRdvrZ(oc$Eh=zJy(v?261gW5n3}|KTrUBdmlcx6<fApRquoavdrMooRQ`cG#$7TV5q175lbq9vN}C>(yq%lw<{A5pn'
    'N>PGly-mfYb<RHc0_`(5fi`x?Evc`SW53D<+%wX23_@d#peyTgD0$ewBM=JkJP#M&)iX!=zCYN-ZY4B)2mMR{3^nkJKZpV|u'
    'go1Q91&KZ+SXSp+4OsC3)nx|Qo2?iGW7S4_<cnpPDw$gbGFjKZ6`1~~zz9DwzJY@_}HTUxFvmr*OD`PT$80^Du!Wap!~IikP'
    '|&#q(NEUs(h&Z4WWD8pUny3TL}LF0L<f38YBDg~Oc9#<Dc!qthWtSWck{yIAJ^d6n$-_?ENSkg5;($X|1v0}!1=4o=HU0NY?'
    'h)e@&n3o9%-cY;9kMz<h#udoRn93TM`MYs#u_;?NhCO@cIyc+jpD2=rCf5dLr3n8`9S4PCNhiLJ78t-oz3*RVQr}cqC7}t-h'
    ')wB!sGY+{&ihvW2m-BwWC3W&@E8?lxJWAeKEe9!vT<98IO~2~Jbp5K;c~AR3ucOx(t~ba9w3t9<Rs?gKcR%ig`S3+zYU2ZoZ'
    'i`<Ff+{FA^>-@Zh&8R)`5PvL!Xjxc7oh3rhkvH!^gsvr0|>pHoOD@j6hUgyK-ou=8+PfT=aI|c!J?HKDb71)wf-P(dRQLdN^'
    'yQB@K?GNC74gI}nYBoQFbkAL=2cB-567SD0_xai}+N>X!Vup(*{imfX?(5X&Mq!j@+-zHz<9ME~e7Bpy8;r;n0M*NiWxUTAT'
    '}@?qOEb?qv3Cy>wD^G9Ge>x@|_&+n9S*U<{f*Tb|OzYIJNjNjQJS0|uK(i(=8tSBL;cV^+MB&BG`ZWg&BuQSxOTSPz;6%2xh'
    '%%U!Rw(C&K0aO9$QT7|Y8qmlzUYEdRBu-7ulXi$TC_m8hsr&$em4lJ+NOsx-Mx_UUu=0*HUUAldePdEDY)<-fdniDtjBTylB'
    'Dc{>!93^`FwDNg>~DtNz(e&<YK9Vw1VPiFl~{%^faCB}ur@RXD|r7*b$frl{qrw@a4Qv^)R&*&lASs|GJR?|(I)6+0|*V4Gj'
    '#Arg2TqJxF1eXjOxQPCPtxv=J%~dYG${zaO019=rfSKbgBz0O#$}X`np&WVw_z7GST??!=w#v_>D_3I*F0s8ul^y)JVTczdM'
    '7vtlO|@S9IKKY5K>?`b&K8nqXAlWcF<Uz)Ocwy$L1{b^C?><L?S8f68%N57RYQKsuWKk9|6qqwwXmTBvxUOVPYXY9Gy69cz&'
    'd!;KQ)=weVDr?fooAmZs}n(B8vn-U97t7sZW_j<++c+*lCZWF6Vrs7J3sifvZGc2w&qs&%i#v;-Wr+DoT^WO_YkicHxzD>S!'
    '8MGWxKyy|KoF2Zr)MZxM;8t_}jp|}#EkH9(Dgbd#^Oz6Ex|Uc^%8TF(@@03YGa-6EYH20NTGpxat~#$8dTKpPZ$X-0G5MWqc'
    'owAczliQ`?<8E&SB+2<&iC0EFDMqhgg8mYOPs-vO%k(aCB;R<9G3@;ob;bd<E?&b=9chs!9J$g>S71|_-+~{|47P#MR8X_5y'
    '{MnrY86~3mu>;N>WZ?X${uuUlp>M`EGT}tEk-GG10|LNc*`ORg_m*8fSB%=&ASYjIaw>xa<M8>-kb3K+{oi(fSHx930#FZQo'
    '{~z+`pi4h$@nQ`2)?`I3wtcJE-iT-Mb2n_!lxlR)-CXKC5;U0m2)5@io4(jB%J&jz;0GGB@4R0(=eY=v8vByd>sMyxKqJZDD'
    'KIV2Jl?7S?d@@dPP;>$CZxce7)5`=~m$T7n3Pm!I76ah{ptW}yXiN#=~B=VFuOfAWwt3iLkB7J`x0S++4$Q)lKX00!`SX^uC'
    '<(jm6B2m_fWVzfXU|x5eu_V|9APXIBM%oYf8!Pp;5U+AGv7q3ois>(8FUd_V4VTm`58gq&bC2yg2W{oHx6qvm(29=)<$*1xl'
    'H_Uuwb%AsLK296k-ezb8S5X-I{~)%7jO!hjTh;&Fv=^z9^1>g1;{#+v(sRf&&5|Ex06p<<DChT^V3-_?GpKa44-73LlWTq6i'
    '+&3nHg>1bk2goJcIRjHRQzgyFR6CC#w2(8dB7d<x7i2ld?39=?%t?#qq9pFPy8=OsA<&W@w7$nTKj1eDgSpsUkEsbq^!RGij'
    'sLCol6z-kK9$>p#FJK`1>&neLf#DgLNBz%g)rCsx~BC<;xZu;|-|eq}N{H`K5ZmiHs|F90TNN)g$J1{~X&CK-!B*}^5a2Xm{'
    '5JD|xaEjc{Ic2)|-d8~Pum>>;x=aM`VI=zRl8^GBD;P4k0>QRwdwlc*A`5MePc(;?ox(^hGJ4<6xvXw8J#-c!DC0B$5wlI=W'
    'Zu(<fyhTQOLHeBY7i837HZ&Q`#Bs(Dse46{X5@g7qNwZ*q{JbItO>B+Lf1*l#+y5b9?Ga&6V7IvJ%SEOF>yM?ldLtg_Y42>z'
    'g}5`UE4>#f9>D0B`owf+zNMuMEf?TvPO%z-2byz5&qnuc4Q)+>-eiAAUtw29xl7TlEl|}+4XVE&aladfw&hqx?saUZ&KFm6?'
    'aSqV&OLnTA*X!rV<uj6$LelIXFq+@3(h5VSC^_qSr5d1|Uf^`Ux65!<<2Dir65OaySTkJ?C2I#>x8A^CkyKgZF^bsqP8>3mE'
    'zgUT63AjdmBYu(X&DiJ>ejt31(8S2`^HNYDfk#W-KbO9gs|+z_w&U|L!n+nZJAdR2@*&cK+Mp}K3V{||N->wcMS1~@Rj<lrH'
    'Y&(3WFXL8Vd8ks?oJI}W){7X&!*OZ-k(0r8l;d`IEkaU0G`*Eb#{xm$fXeAgadw5WNEb;N8br{B_s(YRA{h{Y@NOc=R>?R!p'
    'IFx`Mu4@-jk=}1{Lj!2x?6=vQpa^y>TLx(@#-`0}^WeEuXyjfQi^^ZjCvl2C-jdj*Ird1`F_`3j6QfLmu}Oy68;eM1^BsSTi'
    'J4<23Z<MiAtBQ0;S85|?K)zZ0TfJYp)Zr9?uDK-Mr3wmk`WxjqG?WAs~F@a`wICERw#?Q?H&fx8r!Ewwu`woDYCfyBOv7t;M'
    'aRr1NCvBMGpNvlx+(V+Rm@K5Z&oRTs@!AlhUV7<Lvu>2iY{XzO}eG<14CrX4+UtoSAlVv&Xlfw0zPeu*900KjTFgh_*mwsde'
    'yyyw@=t?V-{Iy+S+f3X>ahgbfT2{T$~k!^ST9DB1iFAz_5RlPwGPir0<d>K5CkWv6P<vq{8!<+DwaxH7bjpUu~gR&GL4|9fZ'
    'qM3l)EZ&&T;OI>HiA3kh$-4VDI&1cJBhPtlUx!r<j0bub_(IIZz7v6ZfQX*!QffV~)?#t)@A>)<84Uwj%+ZgAYQW)G78yN%n'
    '5k?dAD;IA}H^YUjb1U4f-{O;SK<)HFlCA{9YbRHnuU9QUGk>RMjnt=jqDQ(!dz=aF(xYe9HUV!}-aDsYW+`z9O->-ax9@mZJ'
    '4J)f7PoIsB!-BsP4;-2vIZ{!DFX+}8?>Q5(bJ;j?nqZpJ@me$iLA-o=(fm%CB563yH>1HDw4b<{z&&b)U#s{9M4KNrm!F$R&'
    'idt@(`Xr6@j5sx;M#sf83W<qRDWnHJ5cPXb8=gO&~qniL1mrRMl)E;n&FV2(Co5OkiY~UFqjO(C;Y+oimXf1pAXEZK?R*^zW'
    '45#bwa^5kD*Y)mwvq^ZpRim0hz&Y7bunk85McPr=s~Oz>Z`+)ZOjJU>;kFaA;jCf5+j@u+Ijj5vWpNL9-G!wT6C2;6cEv*0Y'
    '`#f|>~^4WS{Gy`kUJrjSQu>gg4$>-OZ-yLMfg>^wn4X9sI5agY(BGCPeBCJ9!n1kF#$lAxnM=dw5DNw~$gp7<Fp5H8Qc<5!C'
    'gXan3nL$IA<m`Z*PLQ&JC=5%@gRk;G;zKyStH)XxvSN>!AGN0}ZgNZi>-oTkK2!x|Udl{~(}tDkoOJhmi8>ye=ShMnURA$kx'
    'JYSc#Ggf`a}DzS|7!p9k2U6pDIe-;rdn!QnI#739Bbui@ma>OQY~<6awT=h)hsdQmsEw9&xvCgs@D}=;T{4h5X8&^@{MhCG^'
    'jT5RfwR~$tM$moUND`&?&KCJ#B<et<4iHi;nIiLHcv`dI6k!N*9uQ4%G1R%v-HKZ1z?WM^ihD>SV&i0bno88StKbv{nU;f>0'
    '%39cD~Wkq=79JrW%K(ePn3s&Y=-(ke~=Y<NhrY~X(BjvJxzu$grd&m#Uhd{HLf>pZI^@B48`Z>|6kf5xs!#}C47^;AyZFOqH'
    '_5z2|2;#~(@YNdKiN`qFP;Sg=aDxDelXG<dkL=-tJ3>jBM&sN^P<URyNnIQ;c0xZ&NJ?`2VM5j=f{!8A}-I7cjco%h_x>(>`'
    '(16lf5~dmFSMjgM9)UNnZfL<iuFA|9JJB4s1F#pntfTS#hArQ$yLpLq8nDNgFV#T02f!7QDx_JuS|2^o#U^V$b^mvi;n6Z9j'
    'gzP;G$A6d`#luAR9TUrGC+F~r%3@142$!adt}R^9HaS7z}5V`%IMuP50r#@yW<A=BtNF+xnug{>7{bPS5)e&HT}D}JJ14)cs'
    'rH4O};l#XzPoRMswwMb&Vbfa(Fpg)Yz1$kmsKXl5O*o(M>(r8BYpcHsX1u341l5L_{a4xP&_MI{bUSOuDE4Rn$6a;w+hR#tO'
    'KSLnEB=8bPz3?79}=Pvyh?3G`qloCKl%-sxwN?*JH$6Ng!4gDEP9L?_|lKGEUyjh%j8wfEpH0f?!=R{=Tbm~ccOs8m-JbLEU'
    '_gwhY0MRDJ(iobE{17GaDF#gwW_o3l6rtpaZ;r|CIqA}^IqwfD!x~;wzPp-@kBc_AlaBY>s&KUJeDUGD$^ICbMs~@e|$pV$&'
    'n#(fh?{F<C?^TJK{NzWg^ejgu_Q?+OTWC!B8j_?qG)=zgblG!7NQVi%V%)s$;AwN)v|_ged~Q`0*>7I}UIvD0eW4)hg03=TQ'
    '|Xl*mM9LL0-0r$_OC$k6$+^+j=bRe6TmmswO!@!teG`)G>OTkXCswyr!u7U^pd{_7VETAe7j+$dCx)ZL$!Cc%tP-70AtW1nD'
    '%qo65Z&><R}f17(P0|<0jV}Itr|G)o@>{RBA{sDH|pji^*G+G?e?+?Ca$jZ_WgE9F`2%>f?+OB&*$17BxyUgUYsz9m>tJ&{f'
    'ARw;?=W9D`n-06|*9stnTfU@c#D)xdhATSf8t`fCP!Jw=0}O-8J(Fq{@&e6}&nhfZZk`k6AtH<j;XGb_@sSqu5%iWj>WIJt-'
    'CzY~fIpGEFe0ZK8vz1%y67(q*>^k9iI8tH139bSnYeJwLQ{FFvMN^w2in1X=svG<YRsfz<M@bWQE2qw8mxHRVqLR#jB&*MYB'
    '&h{d&w{W(IwQUishRCrows<^C^S>{knkfXtz!IaQbETsxkvg)Y-T^zZvB5Lq^;TY3?t6V{@mbcWFs7{pD!HSSro(wnhAnD5%'
    '2l)D><*G(zh)RB>I#;_sOL@yPiIq{oK6fD?qfcKdd5d7ZFhJc$>l5?UbX0VaFOF#w7OSuWaF3Ef!S+IGEl~2wvBx;PA=&Ixm'
    'W%LY7E}-s?a4YIDv`!oG>@BYHLPyY+x4#naxiFPj;1e=(Ol&?)!*LUZ@c$H2<NG0xu)QX<gUEuo9~Lf8*lCri1pin{XUvA{Y'
    '#e1PVKZ$xiS&lN97Q1{*VzFIpm;>A)+v;)+jH>NmWDP7pq3WKdg=nK3izonUFE*LzZNph$a8L-$dZ@0(}U!f={vBPmj9QgC@'
    'pq}mKW&ad<yzyPXvy;2!L<Sv`7?n=QUEA_!lz+;giR+@4~eSlyJfx3RmTpd@{n*JdSr8G4G8Z7jGraA13hrrW={j!=ILNoC*'
    '$a2~w`qcepR^53>0>eQFfN^RO+;IZtI3C2|H4(jmSp-`&)q`u1|5i%U6I&*_Z!c7YhE~&R%q?=F2mm$G-jbRZ?R_yE6flt(W'
    'Jy1(W?b#AQ))4e1_jl4M=6e^pyY>shg<m`mzAPv!Cuy$PZf_roJvDY3I5n7bdVWPPL8*#CS(G(C70xY3~oHWq6(@{XVVeuO!'
    '52<bAb=wH|n1C3hDI{Lk|^a#Gi+i{v2_)$NRe7`B<qf#9OSkUR@Isc2uopXT+y9Ri;+b&e11G%F6D#KI^5>E5yB6Ybcdo>45'
    '#>NVECE=0~d}<m`7)GKJ%vXPbq3JMbSaEh~9zfiSb~MW1SXf0G(*=O0Qj$e{Tbig)YVT8?&S+hPNgheA7lQblB1uB^8wWjjX'
    'U?%8e~CGO`A2R`8V^=y(E=g8?=K85nUMcuLU>A3~oH>_op7I4u~U&s`tHM>YA%>PwHoxQ6UV4~n9KZ~GPmO^LGrWriNfs!2S'
    'G<dGvXm{eNYh{94=!|{Vb`&ZyGv_F<5lwB#t^<jOD(uz&+Ww$0Ue^w|FmmNis;4fQ<;Q^yX|9;c+iEeL3yODs(-e3iW^@n;9'
    'HOI+g3CM0xlGJHyJ(`MMH1F1dCwy#+2l6X&mnm23RZiEC0SS-)7lZR6=gEIDLL|s<wF}OUftF7)Au?-m_yTmMkc94k1uH`GE'
    '6Owm_XHk-vtEe9q1JG9V)ykWef;4A=_6C_7~m(n|bt0%hzMWMWFuna=!UCn%um$+&toS_vLAht=7u%c#9^Bhb8a1wv;jN5p('
    '%yP}cwpxrIYw9YdC(B(C4-k2MWGmUoMIm{z(Om(`34B&vnr1D|Md+hQ$C?aLXJ`P!n*Cy?}2TBaI8W;odU?lzR}8YY>S(yXe'
    '{e&yD+;cG9a`X$9Dn)7^y`WCvIgo>9Ms>ThbRg$CN)_U`6BM7f3{9CNWFC9>e;&z#4K|lG-A%^!dI4?_^+c=#I+G;CCN~l><'
    '!6`>xd~V$2kW?BsN>9SAU=b&umG-Sm*@3_AWiz4{4&_eOKLmiol{SW?NoWCQ{A^Y6)<9e<Cb-qwgn2%c<PUVr?cfS+&HE2Iu'
    'I{`a&*dY_HPFX|PDE?2n{yEzJ&ne#T-ZlYbs@H%jpk}iFu}6&FE&>?g-i8&i1D5umo$N4jYz$MbJQ~M$WBU+d}&Mo#n>LB#F'
    'f!3`jLi5HA(i8!APzBSU%UBTzM&emAhnrbKH|o&6pUOgdq<SE)9a(6zxnU1SGhbg_B3+s+K5|@b~$NI|?1N^CXSO`fZcoq2i'
    'j*dT<aitmYKnJ>nCx<7<0^^w{hkuiyWm$_&Vg=`<PSOI@AdR1Vt_F$^JWPY8ZnrXQAeoFY332$7$<P{&XVABQ9C{Rzo_rbvE'
    'JX&x(eXLfsI(}s=6Cc9IPPjHgBvh=^m9kSR3+WtTeRmd6SBk%Hi@A<_spTYcP{8onXFI-nBsSf1JubM_2>QRt3POC3AD#$2m'
    'HOo(vgb6E>qa=>XBr8zgmFXQdLBSDSDuLgp)F&M6wybK^^%n88Fpv0no(LeR4WhcU-fLtA{6H8fh$iKCPzAD~ei_qgPgfBtn'
    'FH`I(P+MjWp9qZEC%3_Z25Yg`Ge-qiZhkOj)59(A*<%vqQAQaE=fZ*sE~aGe5jMSp5{p;vFm38>m578=PFYQ>UzuIpf=T3Ac'
    '%6KrPV6Q5RmpWO4j=E54tUZZ$zrPlK>sPI2T{-GGO=X=E&!c%^Doji^k@=_>x7T#4+uW2s*?n6XrGx^u*h_bij|Dppmm$D!V'
    'Jp1F$i`b;Z*F=E|GRT_YVnH3LwZ0R8kuqNg1<Oa<&<v3ndDA10b8%G(510N02e$0@vl{*SZBcfuPbY}j(Q1#k7#kFdRVZ5Az'
    'Tt2Zzb@9s@SY?&zvmj-EPnPp$`RcyLA2jn+j<eKE|Z)LeR#&INx%8><h{!Y@u$!Wb!eeP9EpW=Wvmx8g4jNb;=a&7pb7&dY{'
    'gvj2KsR>-bUDA&wp=BoqRZ`W|;`<;nvE*>JOCE4I7u&~}?SA!x+GdkVVCXilMKxO>M3h+7V<fQo?D`22rtTnbh{_%Pd`rK|w'
    '-3ZpLUN~xoLtTwr0YxV7D5MXYB{3B;Ci%D!koqPu}b%3Vk0FGeg0cHBlol4x<r+|7PJ9!5U_9utOPNDiry4`HJ0W+v8bz<7b'
    '?}7bO->DwuZ9@XV-gHl7z@k=g>R?rKv%{xFX)u_&hW(Nru?cx}pZUPK7j2XTK+Xn!wV5wW6A3ksQrzV8jTSO+8oomSFAW1Is'
    'AtU11r;^ZqK3a7QEv{)l{#1inQaOuMEL@9=gU{NCx1fgU!eLHbyj?@x`E1<qb4hF#2A!q$0ctD+SEnROXa&;aZ9ooN!@E*z_'
    'R+-t5NqJE4JW#2;xi7~uy?9}OOl^-i{tCWeC+EI+{zgJy&?2Ab|RveEDo1}EWZ{xgdMB3uwn+FL4W&K3{e3>C4rZ?M6%E%$&'
    'MtrI0R28ck^I^4@{XoHP0dO@UxldCn39jXVqs=m%Tvq*HrX7%GNU_)})1I>~#NRZ(qO5@|bxs9(^jqwD?C=&1-CL7yh<L;tM'
    'f8|)6%-5mHdg!9)x3!*C{WM+HOnWdq<P>%eE|J~>(94@D;BLr&IWNtb+e+<G2&{D34$tB9eijbDFmVo1yM9<(>LUBNrQIg=4'
    'K-K8kw#T%7iX`5?@G<E{PIkXyXL4FA5d7{TlPx;6^cfxXOA@ni;Piu6Z9krsDDAopawlX?864b*k`jmD<2tEwW%y*VY6#n7w'
    'zMc%xhaQ(m!>r(LbD{y*B|@*VDf*1Y%)PC9#@s6BS;jBO_v&rpvEPMHp}30Uw780|;$`FL+R<{$lclhkjM`51l4#|)BmYSVr'
    'UYBgYDN|%~jUdSUIQvi8A?04NK>=-B`dob<6%l+(L(*>@{Z?E*uDRvmlbF~GIJmZ~#Rcl%Kz&LQkP%757NBL%!{s~#YKgZhw'
    'N(LEDPMZn1MlnY(v%rEU4fEKWp7w@CWMdl{_PQ9nq>4u>eCI5qkpX}AjMQ@in)tp9-UG>elL0v<tO7&h2}D+C4nvYTWJmv^P'
    '05Y5Ucqh8+65M7PnpeXRoht{?aG+-rI-BPGg#yaNl>)^eREz-;)J0XDcvTdP`CahET7GcRL!N{@V<F&lrhNSOJ@@`SjiYloK'
    'p>7rM4YMP!DU<)nA2>gtp+4vQehIt0&({QmpG^MZeN^MzQhIy>`@W2DW%p5Cn!$3m6jixiszCuwLSOH_>(7?BohMyjEK56PF'
    'f+O{>$W`Uy;zVs1v!&Y+4bB59K7CQkREwaF>_T-y2lcAioLY>|4Adz%<x;(Pj@*eG}h#=x9TJ<zeF#9%7L5xgtL8!uAmpZ_Y'
    'Wxun*31MiGO@d!5(L#FC2%h5T0rFBNqdcxIqJpA8nGhs4R>dU4C`0<-O$2?5Z=rZaM2EfQvX-9>2tI(NXh<mdTvX`v#Hjv}o'
    '@Tyxs2Rw<2Zfx^^5nBuz1ZJCRK8K$^uT{j`c%B1|E2+LHYRT7K*k!XoeaYIA{n%TGZt7kA*dHWugG-|DaT8s1)J@cPJMQ&!*'
    '$)now;YEJSE^5ZoVT8|&KT6siK!<|22IiDnXNGOvk2(xlQ?F7L$Gy?Wj4xNi`bi$Vase$8QgzL8#HR9s06JDA7iKqGQD*v?i'
    '0@^@pC6~&Qvu<gc>9MInwf&*ioLdfk&tP=p-Iu{xZc4v$t1&P`U+dw0u)j=4@*~g-;fiZ+?J!%evZ`HRid3{?arbA+f_Pwkl'
    'q5nn-bhX86@`qFtC;maO{6C-zkmKI(QSMWXd^%XQE(#XCk4)*3%$8%wE9Yd4o1a5w^(N;u8fNQ4}nYK?5k7mS0|w%mleZ#~&'
    '*^{!2DlSiX*ewg5POQh1$zZqzasOC*o>W*`;h?;~rwxn_w$-HV7vfu)UlO)0t$QaC%(a{cm4Pb{Bj@TPEB_NbKh4@C^v8~wb'
    'f(n`}OyP}@HGGt0P@-axTge-La2rTEdVEH=_jhVo&1{h&iGyY~%q-0$pBG2%+hc3Q?WJLszX6V7uXdXM-N37=MZYNQGAgYli'
    'r&A-=Ig4YM)jbFtrb3MY_#;M0BoqYM-tpiIaf)T%E)!=$+W|SCV$(J7rzwWw;rmBxQCKb!3Qudm%p4NG2RHH7o~Kz{1TkIQv'
    '>$=PCeY5v^)a<HV*r$<3Q-T_npHAyXrKJ%o?~c_@d4e-0!YLw9I*_RT|+mUvFSd?y%S?r2PFWrV8bM`AldYA+p?Tz65voFTO'
    'j7K>ujtrr;z&RzS#kFakiXk+w;#!QNL{W<4gaG6(O39IL5dsX?PHY;wfm09dt(-ZD1!gA0-Z_x!!IT0sQ>qz?hRb3pui3aR0'
    'o$ptt0{$!KBZ->pmbBOe>5$bmdEjB;0Y#<E0`-xnIoY-CQ5Rinp(^|hV*J@YR@1tfoJX6hPc+{=iQ;`;S+uzv?K2-4E6GVN3'
    '<nt{x1ldZ@PsR<xe9SlMP0$EvEN4}pj;3tFKJCN<H5Z9cYwnz={3d^Z27~{Wb!Xhi61%D)V_+}_@4A|}ZGB7xgOz>L4e?ThR'
    'hv2~k*i`CYKF1*8DA~D7wX~`D_Ms->8=(H%uTyDD+q_d$&CdgxPgxrIq(VyM?5jy9S6g}@RQ$PPOTT5<)9Ay>P2R>Cd)GAv4'
    'nVZ6G{{s-|Bf2jd`7#Dtg3Of|FQd;g|}));gaAK`LUCFuU*z2tMfTQOm%alq&i3;{PTM&Klnkji!Yb6<OOWS<=4Hc70n!vzG'
    'Z+rQ`!<L$*e!<g+&*uji0Bs|;pcE+~8RR?>H2C}hKtLt;q*ruiT4)<*0C#WkYn#dvsY1T&tqFVL>ZA9qlDi8+!t^e`8hBTq#'
    'Hx$N(<`X7nO9ZxE{0-gTZVeUD7{e6bl26f0{^x-w_zb1llaQW?dDQe#g+H!)br3eD>=Kw7Dl|=Yt=YJ&(x>soe+K*)x&Q$N2'
    'kxsVEN;@Fss5boyCm~3;h29mBOun$t7w~!qR0(g4lLH8B_%gLimS1OeOZU&X`20x7a7F}S-4+b)avn1H86NQs8U}xEh0nnD2'
    'lGaj9{g<j0tYsO!XS_>etq99ojM{Nk4zv-%mfVSaF56tdVD!kDMuvCID@DPvR9HqYiYm=$v~xgh#h)RG|6>{R-dh@$q)~_f!'
    'G68d7uYxgHxs$aG1yNp&s@)(^moy?pCtA481zIt|n7Tz0ghw8ffc@jbfuQ=yIv>Wb1IqXI?9fqcoa3YNFM9j(=Y7;$8Q?7^='
    ')iTEot(jGV*TW=lDOG%Jrv6(K;Mn2hcuWr)5j3X4y40SLT^&4zv>A`_5D!aP<eQIOv731S>Vw_-ik^7EXYHpYw~So5LMClD='
    '5CKwbqdEhR;h>4|ZzelP{2s0CwyQ1OrtM%CB<dvP~28R&CAN;F2djUhfEW0`2R>x_>!uOnle0PIUa<nal3*9d8+6QB1<fAay'
    '^?rJvp?4i$95WENMOsdkC=&&1#?%+=Y|yyb7fIL}6AWiI3n75XX~j$M(va?HOF5a<*(BcjEa~-;z8;%kKC<>W3q~7NNw~+rY'
    'IXKC>LKwO%mn_JS89NW^DBN@=)wQfKJ0Xwo3gf?aM*?}Mz<HGLfD7_iQ)I2e~&?)?#p8&*OA<tpvI$xb4#lQ{IW?_YOv-;Oa'
    'lS-{Vj}HlT_`fL}P3`*oRj~ko-D!96W5ONiC%%>}8d84)8=fsYM;KYqfT>PgAX=#jmGX57rH%xvhm&K3wYcmqEtKC$W+P7n8'
    'C%XoqDr=L7ssp0nr4VIE;EBjiKm%-^BCK2@6G&8|{;2m<UW)zWAk?Go=aI^=9V_FOd+5xXKD0)OY`hf{n{tvigNwlew1Y5iW'
    'Ls!-CZH@$T@jF{ASb`-K^m(oJT3cu<j-Hpu)o@PADh+M61)(=6xZr=XeFH?VlXTSldA5VvnD?&5CW2MOk;GXtk#HOqbYD-@I'
    'jTldn;lWHyWy>=!^a?E_NI&@Gix0WslQr}tSG8}PPr!oAP{16+FfD2k5DSc&2}=<jXFsX6py_&c_&*Lj8K6xNg6o!HyB66Jn'
    '|h@Co`Jo8L6dtpJg}I0Y>VT>p^HN|BfM+locg2jSeG#$F~n8Lz&1o|_d=stU$~?Q4IoR+WLi;m#=WT7e3s;CMCYy7U^tLY_-'
    '=u_THh?>^qv;!LZ+sv#z#q#ZD*!ceWxDf^Z#a38+8+#jRCtPoF=Ng?2the+*izpLVilSP-CMrYIvF-Q#o}#kEYdC!Y|F1XDq'
    '39wBN|{<ZCIi;Aj|Mx_c{n=|w!x(xC_pj&2h)b*bvh`l5vu>uUDqv)5H(PXBL}Sb0AWIm*<QVz96SK#QRh$=@!SyptnX%U8Z'
    '%LM!+U;X(4BKB&ffmF#NLFghC{<}E1#)n2yQC{mQdVWLwBv8ZRT@lYeo!Y4|-rW0VT{mpvVyS)`XIzT8R6h?T0A8BdGyTM0@'
    'iC3k?O-9Z1ZOw-f+|>=y+0+9h%P81H(3|lToZO%zV7dhX7C4VoUH?t)s8;|QMJhGQ%sNCzoU+Tc*c}3j{Q_kcaT8N(N`n7xQ'
    'j<&qdCu+5B4uJtkx{<BXuplaJtuQfYOtgWLvpRcb~fsmFj8qpYuEsIV8%TJN!TX}_Q_ylj+(epf;c(1&3;~fTQQ|}kcSlVq9'
    '{@gEhgH8uD`f2E2nKL$+&I~o)d<3euDv#?LaBK2e!^zVsx0}{9@HUOQ3&Cx1W=^{O?TpdsV<`cjw$oUMKli86Yf|&co!@M2K'
    '1y&kEP-;>v9&Z^pf_!P}_)@IKw7w5P@kwdKMpFDzXfsD$$B=w-%OE!BxJ^<(x|xTzU@q<8yH{@;keAn8lfw??(~4SQV)ym<#'
    'R(grZw#2H?j=hwVj(KG^Pl7MBfb21$hw8>aCN<vfStfXXC;vnTSJ$yn?q{Oy(hZ)#vt0C=<?6i!M<14uf1<!rMU&qZdwo}Os'
    'oH{P15qtaXkqylSpY3{FtfbnNQf_dn!PttfGl~=c?aV>ox^W&VKrJOKQxAOtWzf98T3w>P_Lbc?i6saCBL~lftU&TvyXP~=*'
    '|exwS+W@7(z#--ohvV&B}%&37Ke8~Nn<-=78>SmLotFT;bryb2gQY1GJ)~X(aC7?XD>)KyvBYMR5U|`q~_TBeHoT4CqT~cb{'
    'MA(=X$M$3zRqFiuT~hCwh8)=!gqauRRI!%#{}?*G5mgs4gTvl4q!YaK}_LwVTi_*F*1Q;d1>4e+OexqoP?1Ah1RgtM!Z5Xta'
    '~X5#aViUmhKs6Nz#1aV)fsRb>`aL#|J!?hPe7PlC>iS;w}K)_}1(88oy6MRf_9&cW;whl4yh6TJ6_l+9H31@4tR#s4JbWeQn'
    'UwhN$alxhVkEmz0NiiEZm`Faog?4>==a#^6mMnhGhmeir~cMYyV$*kavDhRo5UxSB-#2)DXz=jx6BFn4Fav9ZVA0QlUXA`Pa'
    '_@jPnK#W-X!-f6gnk_+m;HOw4f-;T5>VfIBXcN!j#>2x|#J$oU_MChn%hfwn*zz!#{2Be`%dga%u!Abf{2)xO!BwzI@0!VJJ'
    'AJh`XeVr_CbRTpY+sKc-EC_Mfo-7{2CaiRMR~aN52<`i=h9Cw7ttiCDmgFZ*O_VUJm0VW5G&;8fH5nt584^MQ#P87)fJG-2h'
    'g;-(xfJI@44No<MG;=T*(qwx7KDjb7N5i{Be3wh^vGS$S3F`)?1RpG7hyan$8Swh3YHk%XXxT>;7Az<-J<e$*_KtgJF53zO<'
    'P&{S5i$e%j^K4Pr}>o$bvz{(Ewrvhe1wUpSo6R|w+R&ulqVTc;=*4){32$6lDU``lxY7ajkt8^xy1d?tmet9bOx>E8y*SPGz'
    'RPLEq_j$v4-&f%L3ES$v#@7)Dq8v$ksQYpM9W+e%EX!Tp1R1?V01i1J>nfG-scRAZEgRF!{M)u#d=pl^04QGeZF63Uv6p62N'
    'cUBq0a$uT)KVLD(%$wBvd=?=mrB!=Flq*0eG8BrBcg}&ZidaoB&j}x$k;wO=B${A6zU|b;YQGhaC%p{B8sE>8`@Khy2)$_}4'
    'GMmMH36=xU}V9RIR@K6oR|}sFH7qW!DpMX7J-*+mXxm&E!5aqV$^Yaz$J>T+wCJkCb(+HfdYHKAhfXy*jm&kpG($4>YE{SNJ'
    '&D|pC<~eM#-P5wE(y&vq})wt-=xWZ9J3}ZVCKm9`lR<gAYZmEVEk=+CQK%_IEX%Sz`-2iy3UEMyh*oCW!$X`IiZ-mV(x<rKm'
    'uo7^Ia1o=Y%>P`sLm0RLQarq+f(4CRfP{OoZwQ1%~9-);*0eN~MMp!6$x$!Lr<knMi)4!n(SVb&g47&dO>7+qZUM+%=BxW^O'
    'piE*6!lm#(4yi)v|X*?LWCi|TB^R-E+XnGQ1t{gtEiQ#=TP(X&P<ejLvQ-E(fp=zL4#dA9?I|L2VC%%0GJAxID8FU^$!3qtX'
    'N84cr<cyIzCK0agP=EIhh25ldo72ummw)3gA<ZFkiTD+Cab9XHa(Zabe|S(1uh8y<s376o;!5D6t0#Dp4=|J_00=-!PO%|D;'
    '2k7Hi8ekK99P$RM!kXW4H2(|PpisqS>aS-tskOXsRvId@{NcxniY%-;R1Cmi*4l~`RA$k;U+X|O4sjK45i*m3!el*Q@aO?5`'
    '0Zb3>|HX@d|>ukeKCb_4W!j>G^a<N9gEt`DD1ilg;Nx%^R&vO^pqvx3K*e>V&p2Audx1(h|e)IZ<zeZ!T87t;g_mUfPWZfM*'
    '>yEDX2%nRsqH<b-BI`krXq5$G)O7<=RVz9b>=nd1;}cxH)dnJr2)pzS|1E_BS9S3C{Mj~B$xu`wFn6Sah#0`9lxLzNAR#;Mj'
    'V%qwb9ItAedqUH5unm1w)5{%I%*n+!kF7)^)R4nmy&#0rLwcCtm?*V7Q>^skh6bjLi+g1rdFcP!~a5Us<F@#>)6U>!@u_Qgq'
    '!sXF)T58zrMK+NwZG0^vWcM;ZmG36rK}~mme!NBzZSp%RM{aQi5M5wg^1C^w-GhBKB%Li;i2C>Nm9S7og^t-{nO5l$>xk=ex'
    'qNGj9^@&<G31pG2MwI;wSZ3KeoJQ_?QePlzG$C8n-#0wY@uA2MH|M}nSF?!C2XoUZFe=3e4&-@_G9n7cu^9RXp!U8atBe@v;'
    'v%jkO69Vp*9kOk-T{=cw?1xl9Gr#!nu_|&hviBDv<c|0Mz>#1?iX}??FbYn+{}s@tsTSRm59MRDdf=B*Vq_{gQz8+VMROOlO'
    'w1pRmg!4{`T{*MN!AC`cr^;2IR@<v8<8+!i1J6ZlTVIZY=h&=UCxxgUjgxM!^PTADG~Osac!wdN~iT7}9!-BXQ}ChUOSuWle'
    '1K=WC)%Q%7|nK^X8w<kxln#lIY*&lP4SG;>gnX0zpg>sdM79Jc@<LC&wg77;<hXyHwXP)GZK@quk19D2sq{NnIs*f*44Eml^'
    'W1lV9p15v#cCNOaM)ZO<R11bRUI52fn-JD77d;Rm%hT;0i^A&v6EmN-#ma+8-To1S0YNWnH>4^;BlUz0c6Y2<;X+t`%pDy}i'
    'Ff9`DyKfvmvJQ8*&J&hT4fmmEE5)y=T2wSDW`&JNm3E1>GnER+Z%f`*h+(7CdW=XYvzL%QhEl<l<!q>6V`ANA5B&4j{hlnof'
    'wT(Uw12K(D)2vl!k_wGEd~hLhsxkxljxp0Z*Cd$<qzF7<){txX;!I?U0i7AepToyQpyG#E1rupc<7^ZI)DXhk-mKHuWiFOaZ'
    'C!5CTF1UOGD+gBdwrnSHthrI{b(%g$a&-3jhSCtl+CK=3gt7csn9FT&#EWW6Lu7Oyg9x>9(s-!a^NtU6--)#N`4?T$kubsak'
    '0<hbLwYoXmu6uqrO`C#v>gx-7FvemXv?^-{Bp*`a;nr$&E+lJmcjL^50wyj{ab?E;;IYe>Dc$I7tW$Q;{3tl^R^d<k2+u>vW'
    'P#q2Zfp;SOd}=7oHj4f{X3p1jhXMj}!S5_hG8U{!wG*ytD%eSje>2Y2za?+7P80`V_OXkvz#S-;4<e26HlJ0quZyJ`*^&B0@'
    'm#zr8gMCvok7I5j;Ze$ez(-uC}?QbF4fXmXA7t4pvcOqt+J}?kOWMnvL{kL?<APS0snfYXeNj)qJDE|gq2MuJNb57`xw#yZ1'
    'cCQca9=udQF((njT`dA^CP~2HN55;i3du4>wfkWoC-6&_7%+pArB4uvZFw(ZY4Un9rZtsAY~|<)W~yPKQueS<o1Jh)7@(ra|'
    'krB^7PO?z@>SjtHWV8cKB2P3A&_aX~TAjGvi&+!clyl5`Nmhym7lIiT7Y$!nxcoNIJv&!m&ToR5-a0$#Tt&b;;dXO#ynJ5$!'
    'vRJbm#qBhjOz?@ul-;8nx-HIk+Axh8_%)U2vK=R~Hi82;;Q`<$|xHjte-<4Rb4g`0AxoCRTz+AtS29*b;rV;X)TvsmKR1vC#'
    '6(`Rnc?3>Ve~-8jJAHhA6h5@%oEt(PWZO?G5O)JaxsK7_r`Hs#?$bRX-oD^~Kg05nkSFO5%7F24n$89yB3t*9VKLV3NV8Q?-'
    's|61sa%xaJQGEefA@4_D-DV0vSCHG%aHXTHzUrSf@|xc7_%-AiE=@|8L~D~Z0FR5k^lFXvuR1lCfZmPP8sj%=RH;N@lxlg1`'
    'D3iv#)xC**ib5AON{!WJWPCTBg4BJcAl=gAr;_?3?UzlOKpW{)g0FM_UbrZLSpfZlzx8LBnc#8>#n4#PH=cTzR)D{?{N!#=e'
    '+OGjd=U_?E*@xU|-dpP}H|Uy6cXgE+~^tFBIH!zaXJI1f*@cx-I-@Np+1;aL!r_`!I5BG}3M<7)C=fesyvD%c|$3Yr4cHQsq'
    '(W1$+aAv7NwP`KA<0mckwZSE!SthbZb?>*(A3C_1gPQm-yT(k*?AW8kn(Z9Q$+8}sfBewp4;p0C@9$(2D)1cW%jsG&(Ge1S^'
    '|KK1%A@ZJsfN0u1)&Yv?K2yug7U|pu;(K;`^#tx1L3@s1+qfi4<znbf7rh=G=-<zaEJ3c-%qwGHM@J=CpG(>h$Fn)cY{^0GS'
    'L%a$boH}-q;imoDZ)J~oPtMy`g<Fy*|LE!qaZRZR4;cZOTFhqFufk<PMk<iQvzj|ML&AX%SC;%1gL{o7^M>!En<{)L!h-reM'
    'ENGiW-R**AvdpE{l{)AH*c6<S7l&?A(KP{?)Q*+vYrg?qXHC1nc$;0Z*L_;F^>(H7ejSH(@KP_H6)MP7z@~gj$tggY?UU8uF'
    'In1!<~;Pn?xfuKmm$!H#A47143CD8y2=#}W$r`QtS?RTT2;;{H3;Hb|vzoxW>h8asl^J4iRrBQ%EnqyY-%GV$8GbSkoqlhDT'
    'D{yWJ&PMbN+tA`fR&3CJ@L>jv^fYP<Uhvs0|zd$@XCg;v))&mHYOa3;SY1OnFvHbS<@9h<<${0{_#j7i8b3t+;m^oQF*CcH4'
    '*DjxsJrop{mVF@}<Mi#1qafZ$2TAw6{iF~Lw>PGyvwq6$`iw=9q8~5Y;lFF-5$qP?t17c7nrQ`$89Xs((Inia)(8loQIaFU('
    '`pcdsq)x8%gG5lYF2doDoR*bF6$JZB@4SOO@KjIGpuwX8aX!FM6)&HdjnVzeC{;DQ1MvdGXb8E=NgGiNs@vS)i#&*;ZRjdsF'
    'S4n#!3!eucSuUD?OwkkU_1KI@SiSd1%u?;;P%_Cfw;;LW+bsWI)_y;#MX?gnNfxS}~%up)lql#&E-1E6wULtMufjW4%ByW=~'
    'LuKVVoUrybI(@`kclY<k1RY}K)W*IE|jH~b+$YS{^%Eaod<X9b^!4~DWjGk5*xCxSXy;ha<P{)|qu2V-n6X}HL@R`$EoWUAO'
    '_#8jCm&!w+K^^k}fm$FPClC;G!nzDd0zA{A4QiKZs=DDqaTDtv(43ETdhsuxvbeP(NHGO)RCG;7k2e5A;G0p_ANJ2t`NI`UG'
    'UC;5W!_4&ySBxZBOnNvjZ55MQ*QE6HV93j)occl2j%kDxrVcZQIQ>;%3RQJe(e3=}DTyAyYk-|=Ck87DZI)1a>DZAiX}!D!*'
    '%0E+G{F@VyBdj<E=!RvQ=D@LKqK^@DDqB(Al$P4*w@Y*%$OU5K})!f@_9hiGwu=jWEPv!TITU;Mn3*0RRhmmZ{Q|Tb}a^n^V'
    'N+U<lR&qZca4KX)%NGeZOU0=O}PQ2F7zHArx)~VI^@{esnC}g)Zh61vYp86Y82-8e*m-)3o;t3E`@mrZN$ZXGAdbveQSBGJb'
    '_HSYq589;|v_UnWqIejCOzXb3a+C$e$G*ME0r@YqK4&XT+cFwTJ9|LbhqO9C}sLQ@<ew_x=<J~y|H!m>DG=2bx_k5fR}%Az}'
    'r>4ba3urK(wapo}DY+d#ZPi=^*Xb{nFty58v9Xj%EF9g{rM;>iAEjK;rO7ibz3if1SJf|57r=VtES;z12zi58+^D5aqZ`4&m'
    'rB^FRhSFE?>n-|hqdA8fL9(cx(1l(R(+)Miu-@53Irdz~42Eq)4<n;Moyk)kZXB+mEAW?|k~BhwRnzBW^9;8@@sc)x=T{1pE'
    '3xHZIyq}LZonhxu2+R4nNV(Tk&&Qroo6S*sf59fyV>P@#`luP$3~kYLVopscJfKFd}E(O(tk{8bwPH?w3{c=MP`J1DogUJn@'
    '4!H;}y~<##qw;^e4q@ySL3x7@b2eIg@_uANlUvh!e0$vPO%o+!YVkUqrZET&Bqy70=$tOW7o0QiqV9+Vbr3)Ti0NDAy|Qtp{'
    '^+12Rj4`D?X#Xycek(nb=4^dC#|ae9b**fYgrTJY4QzAf)}XB>+MF{-aJEj%#l)^aoX(>w8|>uBaOaK!vsrAx~M)1|HuH9e~'
    'by0Mu>!t6ZAhYYb}(izuA`5GsfQnHt^wRGB;Ew}!514(y!%zZn1a~b87tOjtCu{fGC@CYf^KYLYuA*dQv*?AY2&=fBw<j^_M'
    'ax?txp~XOd<;$!2<vh<hNFF>QvZc(u(_PDRF}NpFl(MsjAyozMDe{WB#ZB5MI3t;dmt>=Ncs1<<5327uQJDGyGZwYQ=U|)^W'
    '29-~2ZlN|e)4|?VJF=@jO>YWo0>~X<VuxTm6>om)tJnK<cOennoFB}pXF=<^;_S}IAy3c<Uz8W1<N%=v-%o8{y>@;Kdb?o@d'
    'J5sGU>Kdkh-yr6Y-4{CdxArLLB^iZm+%vj<N+sIa0!}*l7i*NXd@Os}deP%Kq{FCYGIOzJzZ92DYmX;$@l6muBSORDQ$ew7)'
    '+;fI*3QAe(z?2%av!goq9teDyrpWDRIM2SI$wwc@~~*IHw~{c6na59iTL61`CFVC)we`ZaXpMCwqtJ0*?xli|ex!H|f6*CZG'
    '%IT<X#3*>~lfZ}w_OYJ@Ne_caowO_4NPt`5yV>T(#8sF+AsfW!pymA(aDu~SmKJ663ZTP)c=SK6yLDC*$PK2TRa?<51(r}Ey'
    '5EvTs3XKl3H+Dd>zCW<Eux&kl@m-AmK4McnlMV<DD@Wk9=QajH9@Z6)tIok$HgNaAn>ikhtLGs%`BFZLkDtygh;Mc4X?qv7V'
    'L}X3-@(i88(N}oPead!-S)0aA%_h5Fw{OC-FFpmIa4&#z6U#C&AGGs-QW0$(ODtF{OE}9lbndWDnP9w%92?NC=fN0o_?yO;-'
    'Y5R<gn#oaNGM_a9cx=J8UUxh(|n*;4XKz=hpeIZkkuZ{!81dM&9q_m@%{{)XOFtnW3j5q`J3|pMp_0=MIo?f!DFPbdC6*&n|'
    'rWir(>NfKT%EFz`RdPI^<9B<Q!ekcjYe1yfx#2@d_qvBr1Ttv5Favk;%D0-*kx93=Qtv(W=->!S7=<^h}@3G{Mx|6qQF`h1v'
    '%l>*p<QQ4H$|4%lU3xST0@C%6?;2fwBU7$w*Ml!D0$VB%Id3ztX3P~ya`fcb+Z>9$)_l8cpx_q~@TrC=l@ruA$6&|fCHVWh?'
    '{!NUv|2NJ^jC_gXz|S8lGuLLSgHnGOKz_429zXPF)y3n|Iyma;ZjeU)f%HAip|fz{DLU1;j|9mx<8j<fo7WHA<ZQyh+wwMc$'
    'pNy6nzlm?M?tp2i|Wo-^TeJQXJVKQYii}eKD(e&0vAj6S#$$JHA*+m`8jyh=w|1ua7K;)ZVdR?HVT{vJ=qPL)&HcXEx-PR(l'
    'v}@#>=r#aB~C2j}7j^Rn6u%9t_~~;#3~~(&a=dOp(`Z$x8YT$fTk}ErwalvDa<AFxSsysJ;tHZe=dmE-^m{4-6JM3)2vb0m2'
    'FVX_4Hrh3239Tf5Nf5hiK0X7is8a!&OnEzi@Lf2IlK?mH&hy42`qxee&#HCBN=i_BcJl-gMXiaWU2#<CkJ6jKw2LU^)k-SYb'
    'cm9zGY11tPdveU655{T9gn^jax`Zf#E0(7?rjQvAkxlR|%{7Eoz8F+EH7M;L^)*EkZ2VXL)4Ik?IIhUOLr6rkN5}wye_Sy+R'
    '6Kb9uP@ptO&Vd^gbctZCU-6<-E#H)lFQJM%wQyb7k+Q-fe&dY|*rX$ughtLx$muEfdW9G8%fe1T35#=XjD>7dESmy!i(+SlH'
    'iO*^Pa!X}=ny%l=Yx+RrcITrPaRxwi(SEnccMlxlDFWWGAADN7|lG`K<W`Wt_Vijvxi@=g1e0JYRu2A5PlM1=Pkuj-oIxwgh'
    'X@*P?jYpz8ZV6BuoEk*snsF<UaLxE`D(IG7syVd9Nu~>V;9XUd@15DzHgK+q%Z(WhyC)nm(Q+$2Ja$-`o|}w)Zn)>M5ZB<r<'
    '>xB(sQ~4-4?iSVlA))*?meeLdg4KUd5F7q>oK`*#52S@8;=8N6hR{T60~9GW@ups-VE>8LLBr32cfLR*~eHLo^cUK*5|OxB~'
    'K#`ngY!+(7UGqCMSHR9e!yDf(#24Oj8j1Arpkr^JVxGam*en0IYP%Y^PT`H8euKG%*69=~Uu<$QGcj#_yIYT{g;MP`$(+`fK'
    '_r&4dc*_&L*KuP-$VdeYZ23k4<IMO?#4@vtUg<87;txt)qLI`H<u5pmQD_~OQoNF0XKq%@OJ)AA%Z$qVs(ZJz)5MyWQs<b|X'
    'Oh{FDQ2vN;kMD*RX5$)VglA$SQ+U(r(3Kb@PJX<8FACsV1La9axFa*JS2GTnOX;>+NRihyCpF<E|AX;)9N0c1(6#?#p)*$4S'
    '}$x7I=SB+8u=`{5*pHmtp)L^wtX&+kE+m)T0((vaC_Z-=H-G;IW*gPvXtp_~njzwO*3Mx4h<Ae09!-$q?r7o@<U`8Z$P?Pe?'
    '&m+@6A2w$l3*8PqvxeG5@E$1Of1NbG$f9nZesW&1Tyn;l|V$6v11=I*NF@n`%C_OJ8-2XGs#WE(ybeFS(#d^Ip&fmMjzMDgG'
    'EY_$(oJ|d^uP(u9X8NUg3oGy3kI{kVKY(lyH$-b5z1&|LnhK=7{FX6eb*Ot)aunZ<j_mL&$4=T4R7M7ZaHbu(f29|)mw_ZS$'
    '51e1yr?xB+c<{Q->|Ll*Kkm{4#&ijdEk_;);cLrZAHiVaQpJ-RRm<byJpFI$hdLoZ1g1(`0o&cE7Q|S@fnql9aK94M`@L1lN'
    'c3<Fchc^BZs0*Vc@xysD!MbnN+owH`|7`V(rwrMT#a6;h^l{|PD)#|8+w#FpoSWjHRAL1N#<zJ7%h=KhKooDT}V)C3g~q#=4'
    'pgSiy&rIFmZve0|mblcr0AwxJrtI<y2C7Kr_B@OmiJD;l3t0f!?cePat83?)lh{Rs5>$M8Sl`e-lM`X4;N&yax!r_J#TZ)Oa'
    'tan`Z^#gkUUC$BXUG*cs-~47gF-S7%12KG=EkZ*5T@RzXaX2NMxAP)~3R=Cm|7Hm9h_j^b*P%}xNpXkN_2%U_uzL6j+?AZrZ'
    'p7x{#WVj=t5;w<>NwM4RE|EV3(u$ta8N{ub_t2YGU^a&P9iE2SF%upz4T3xkGQzNL6Zaj$Pp9^G4-Y+}P_bQ$wPxq#AX#p+y'
    'Fd0ckI^~?U3q;0u=q&QgU1GgE6Z)JQZ8j>(FrNBsFbJekdli-R9(v@uwmM1_he=rN9~q`#5#Szn3tZH*xeZ&^;dUsz0WK+En'
    '0kZK^}Ry1L51Um`>FcPi~sfZXeO2?r<=6Mg~q1nDLo^EO0}9{kW<p~s{+GE3PR0S!X`bBP9K>(Cikb<^Uk*zP;RsxPl5S95-'
    'j@!EJQ&`&$L$>6oZBj=(hdwN1l_iXk)SY?`r;CnXR5~o$J}LUd-i>8<L=KwLfm6zaeNjbb)V_{9U+0`#acKpK4Mt`{VSpy+_'
    '^)P`{QP=Ny5(PZrfLzzPpwBLY=Ed=#$^)Wk?7sdxs?4*XR#F`OC1+%eYAis=JueMR$V#_GcBx=D3~zD25u@U0bC7cpSSBZ1I'
    '(w(;V~$coaNpnOE?27Rm?oE=$N03ZHKijZ%DPTw?8?6d)n#~jVn(gAgfU@@JUHqvDNee=m@GZ!W0vA(qV?s+CJAEB;+n{(8g'
    'r^YK_rz1%EU36|AQ&cw14W$Bnw(8*7@dz$^s<*jU^QWKi4^(ue;l3h~HyFDklcj2DUCC^kofa?*uL`Z}8L6Y_n+)i=;;KC#L'
    '4!O0xp_oEv0NK^G%7`ujizO`))6lZ_Ux~Y1zVP3uMuUvlW{9X`}8Z*TwLb0i-^PeY)O5SaWuBsLr$<`bG`06O2Vdu+G&JLrf'
    '2#5ufF6GVpZcB?zD7aEaIS2o*<k#79aWrCCVvL)k4K6m&Fd9NpR8#06ul<5WSI`o0ss}0X|AQ&;U2<I;zkO^r3=JIsOV-mCo'
    'GPBZil#O|1R<?a{OaONEnlw<5gMLsp^jdO6~k%j5GJcNW?LUEbeyN6*F)VNvPiW&KFlWi1HgQ}4HPGocc!Q)VY6P_0-5UU-O'
    'a>bW?LNyKma2|`C_deQxpvq?aIUzSRma#6c)dhm}vwMK;dlB8mgk&|NDtt7TsV<DV1W=5R+o-%S9U3?qJ%_7Ju;`AeFw6^6L'
    'z=qYDV+$YAqvRTlUH5z54wfr;tTu#+rV0bz#p#=cF>tA~cqfRt6eFk}>w7J=`qc;ag^^J~8Mkj!7FDJquH~9c2>mLGP{p8mB'
    'Z3W@yt$g+EZJ^nKp4dI?*AN@(ytTl(M5gSV4avNG(x=+MP3=!k82bxNbPBTnr#zJFaPO!x{_cENq!|)qj&j48X7Yjn2di9Zf'
    'voCkDwjtcAmc$A4c&$niMO+5%I;NE4IcyGBixQNo=cbZBrsK0<gB$g^B5_#AlYud2S7LI=M6=d*h1zn@1JBhjqy>=_6<Bq8)'
    ';SuyszR#3<v#M)84%z=RU{9xVJ@*H}9_p#Uu7wu(mQ=Egi^Xff%LYq!_#@dk`#&*#%v01zYquQ%@w&?O3?JDd+)nlXBwD5BR'
    'Fw2`mXUEIKiqFLrq@W4{!rJ)|hEv>#vn4*6Qm9roGBi}EX+C!cve1WF5JT703Zt#aQIZmJTN5>poLyVASW|?M1heC-60+;K`'
    'qw9f|K(b~z2a!^@-nb3=^78aA9?yp*sGe;~$uu~uF5O`ySaEH*`JZSSj%hyH(VlAW^&O7nn)>*8l@T~ZCfD)-F$N)IYGoL<U'
    'Pa?&QR_iXiKXkDjQ5{L!6LjM5OJOJ!Bg5AF~vF|`57zfR6cSeiVyjkMgKK&3$MKoyZc&0>joE^ZD&}Kc8OkGlIbUaIbF*328'
    'm;V87o?2=dV>XlUO?#4(^G}g2uorH)Iglt=$Damu-?VqsL0(Hw#5F2EqE9@?A!ldm<95NJ0gcrBDt<cXW~It;xOLsxR}<XYt'
    '1{B=<G;j<Y-7Zl|8V6yduW1um!lxUO->@JenzYhpeFln!SEuyQM)uoKsH4B+KNKAvX6tIu@-<XYfdoBzB#rO#oHRs6i^f37s'
    '`Vdulo2qp|A7_rIGG?r`kGyv3(Lk4Mr->2y=<@T4;()BX*v-WQso&7g1>?QR5dHPjv*}dS(a8imDIrv8qq~E<5lxB^7@kamu'
    'mWb7#8sCc*Zc^g?AUfru$2hI@ORWti(j|><mfuMmE2Rgw7>;@iSYi%lT`Zoo19=>e&3qeUtZ^tCHPY$KNCk`&LVO7~1Wn!H+'
    'XFc$Zb?v0SCRJKCKQIlAdKjk6U;|XhYJ3!{xpXmr$ng#UEsz<iVoCb^_$~`%xIf=evDaAP=D9QouZ`Uw$*J5kTU7j*fE3Orr'
    '*AJ&j+D~{o}dwE3)Q5*)Zfgl~;u@lk<6>R!xFKB*1}R{IZ<CU~jtPFqHy<kv(hQ^c^!ZPeUE~_X=20*DnaBhnwO6<BWS$ggt'
    '#2tcsqcQtxP$IyPT@Cn$Y<cs=4?qvW<kZ%5M&SzT*TPfjkMk(yr&GXNbf+7q`5@BY)=KUl7s-Ir%KKe|vQXXj$lJh*=Hs)1o'
    '|;T@egm_u|GTb1ov7h7&63SzELfZEHUS|<YjwtHjOD(s)u|6pwA1`VEGC)jt&QW|%xfBC?vii#U<U-T9S+qF)u)ysK5M_1_o'
    '&esD1@@HkkJCzJdO$s+TRZzZG9kyQ=+D2&|rUj?62a2``%CxiHu&-HaN?WZTSiTA5OyZ;Q=DMTzw9oqz>V(CApO{5lwU$l59'
    '*w3>=e*xG$A#w0ni^RYD+c}JV-;{6?Za|dq>c935YxzwRq$LX9b49~(*ou{BXrd48RF@M)hdb<`6oZRpafvCfos-0H*ysYY('
    'p^*MYST0W6ytiuL;2eW3_RCE%!MS3WL*INic-lSwg)KmuW^a8CawZaQ+A%Vj>LIc^yOJw9H?N)BeaVoRr@*k2n+?9)Qm8L9P'
    'lqYol}>+Jz&qM&JYO3E#N@Jw4dELntvf5I_27^txU}YrPA}*MHY;5;IJ24m4$KZCl}$QXz;!m1kzYi5KR@=OM~PPo{J#k|9`'
    '_thK93;!tkKN>$3g$_HO7EZC1L)1C@vrOx*DSB$Y}%n6g%za=_AuieX%oRSG)iH#45{P`$@6ib25IG?_%K2HjU%M4<F?}W<W'
    '{5$4IX^+WtSBs@w$jRl#@^C)E$aDXW!@Q%6p4|r}q(hJ>ecE;cGqg~0SWV-7QH?+@&9Ie2JAbFdI(HQQxq+3f&{VjILC(nvz'
    'X1pGZt9vT@vGIbKe2Q2iORl$;m$oj1EUFkKXkf6$eEznD8CvmWAm*VBmSD3zD^sRBg(g^dGv+fNF0$pIF*U1v9l22OeTxx#h'
    '}2ln977Wm%C(uYui(EdO#$eGeZ>}RSNhKR&x<nFgVuro68SG6N$>Z7ga$1L&5uS<`~L}?2(y^!sMC-j*B2Qu$Ee|aIctBz?O'
    '<lzCtNxuzUk>PqH5oNhP6-UNkEut*?Ob_&pC;TTM^S*J18Hb<@o~5hBvwNMBj1esp-z?vAQ^V}tLiQ4)C|9V2PB7I(<Y($wl'
    'f)UZy!z4Q4orMOiqfj!R~Ez+to$Whwm9!QJexy@NrY)u@1q$i_B2fmZpdjSgZ%RdScwhrGt`OR&ZD`aQt5uKzn*VVJM3<7QM'
    '4slAf+<d9DTejX?$@agA4a?t{c$!J1KW{cL&*QK=S1hyR4^lo$f%0{f>O?&u#Vw>US0oKtRA6v=7Q$!8u$gT90N}nZL!c<XC'
    '(<aLhZd{N6O+t(iE93?3S@#(KNHK43x~w%ibv^CpL=_xKb7o-JVJQSLeP*<NV5fsRsN2vD}!N{Lu!OTjdKK?AEs%2z%~LBk%'
    'hx(C@&GX?>&aiq`GUQoFeuVR3q?2`|bbR(XI3W_}E}~a;zgqV0Ak!(b{OMG*bOknwE@E%GB@_md7@xRhU$$fZ#{f88UgMDTn'
    '5ysx%`<$Fk(>5`rn@quEzkSo85l(Ap={!4n#yBaoimjU$uQMXP_wF8kly;f(s5|F1jpk^)e<E1j_OdkJcWXs>3L<Fg7zjsvX'
    '3?|;%GWrEt0GHC}~Lte?hl2a*^lN#0nRaDSJ3gb}LySAVT%xWr!$Pjbrb}k>ee}P1X>4%f)3W8t+H>Wf2-W<{k!L$MQaP5ew'
    '8Epp_8~vC}@{!UsSu}nn`woH~4oRni=5@mm44FK8jWP_uG4gi5#6F~FOd=Mtr~KPA@PISGRsuD!B{tuIU)IkzDv)GZ4p#61h'
    'Mv{JzCLBx%8Usryg+8Lx1(ddSP+INidIfEQWgTqmB@l0Ak;q&U7hahdF_Uo829!NJN8$~yd&6}FgEvbzp#CO9Z*lkN&3IUYp'
    'X(e9kcM#ZlHy41@SQ^HQ3L+F?&XQF(WQ|L{6(b7e19lhB4|peW^K&l*Wq$K`M7hfG2^+w73%Z;FA+t|KMGja8IGvdYz#agEH'
    'FhS}p?CeS{iJW4En1m=pTqJD9GX@X0E6e3#|pgOhAEUXc>ELSiBdXRJymi6<eLO}NI`%sE^>xb_GtZvG%DHE@f<h6va9yDC0'
    '_P|I>c*aY63>oA8m1P{Nhc}9rc>w?6lk<<)ze?8@Vs2cNLFxi~U;2cAdI&UGH|9~QL=C`<idY1M&XTI^4+g$<wC7jgqdozdy'
    '$$kvJ%*$8B-o{x#-&(Tv+=70t(Uhb21~?#ISdI9%xbs3-hipP<vYcU6;RXr~=WLU`TJxHu;f_t|X~;xpoG2u!ZYlymUW>Gd5'
    '>96}|2pQer}2`*{kwe_{7ys4xIOA82UYF_JjH$^cAY5bjDcG2>9DY!r&s`weeU$MTiLTZYh<rfeCaI5enE3qhnt`Eq$4iE-!'
    '52w7rg9oguMp`eBMGTv(0}?a=Ibpw{>lc$2S8e^fptiuaF!6m6|u+le$@iznJcywW=Z0YfznAb{51^LfWAR5X^Lo5_Xd7i5}'
    'p$H$CRjGVwvncY+A**GpDi#<so)9-12lWett;wd`GZDe461{GgGkvATL(PT9xVFtj+ISwHu3ILK|qiIWQ}q!<~i61yO>AA-`'
    'E#&<t_e#sknIJVV#Kn7P~{xc2l9RT+P?j{jw#+eNrDR4>_BdDGbEOTp*|2xa%X4!?eCYrr<k<POw8=Du<b5+1Fso+|cwp23_'
    '9G&7-c{NG>j+CBM+;(19y!`t59OEw!t;gZlflVLh-C&+B{XjeSNtmJ*2Jy-Cb1L34^@^mk(LaFws65yG)P3|`0Dw}D)h?uf-'
    'KD^x%gsl@-xscc7~JxDYwiC<)Md7B8<x$lr@srarAF28r3g2_YVdb`i8yz)u`2`|1Ues9&-?2DE+u=~Fw3O@n_>mYSKPHBwr'
    '#c<^(iV}IO#0gh->7IYc}|hM1h|9#mLb|h+qcPAT!D7^CApVHuybioS|r3Fkum}hRmSJ3%JFMoW*7ibzAFzu*shteAlmrO2g'
    'YPNpdSB4_rIvs=cG!P_igT!Mc6J5@Tp*90@g-`PrF!#|s@stj$-6t+>N+IW-Yi=#8t?Spyz}$YY;ancVQSSzorQ`&FNR$jM&'
    'yAMJwb-aOdkxdafyl(i7vx_a=Y>2)MMSOpuzuZ3BqclBltLYdkH5tQQ7tXV+qP_wy~*e(`@Sgq^9qBEIPgsoB2VsUCIN<7w~'
    'qx0w9`l$ezTGI{OJKT&wA~=q=Skn0%M$C0NgPFhEA--d}9Y$4=S6xv#?uwt%PXBXcZ(!NT6IvZs2g|L`9y~EQSVK>`V9-BR_'
    '>rAc`W}u{+b1N`AIgT;OE2up-zl~~xYvE|aE-FPs~eC9<f)BWe?XPKyjHNGrH6m3H^y%{Q9i4mr^b)(>AF<^SzA<xl+`s+p!'
    'C>G>=_VZT}OS9<XHiLiq3M-TVKG1BQD9(JzkEElcukTY}QJ+dV8xA>OmPb$u_8+B>#jRT`5Sx)&xBK4Q?@aLiU#ryfQBwtIA'
    '4q_Q>LC49}I#Fd;A^&Lu<gS*TDa4qCQ=g0q+@NM3Dp|HrX8dizT!xVwHJaLo1~Y&;29hKLB;X+UHS4#BYQLw`fpERGye<_{9'
    '$OTBMo-udj-eds`hFBCZR3@!TAwJcbyzqd(`Xqo4-K?cZ3P7c;<$Pr{Pb)t1H^C*9$kD2fOm1Hqv^Vm)x#CPAtr5`JO(pdrK'
    '0i2a%ODd8b)8M8-lk?#=N?b`@^%>=bhKg~a9oPHtCXh4qR7zaNQS~SIEqU*v>LYnU)q~-aHuP_QO_>5<)$Z9JRTM>qp`H7k`'
    'u<K}8y~|v%$44IWcXu_A20A-+!$ghUJ=~X9C$gK1=-03b3WhksVgU-`#fj!TpRg-@ryC18el30LnD~rkcWtFQsCCEF6nc8f7'
    '4%fzFPWX$wECSEl9u_(!MhxW%(7D<S6VLU3tKq5@%rAa%dXG)6b<1G0dIJy9EFY{-_7U+Y4{15&AnMfM>&-vN2isj66ZdT~$'
    'b2oD7MBA#<H5cYOL2%-Q+lt|JR5b}dZEPc<un(R=Mdp++yDG)70!zwVyx{T>IVd~n2;@MmTCA^4BCw!Z{76@H!x6=4p0b-*~'
    'VZx(k>|9~Osnywn!B{Rkb7hQkm*82s52oBLgwJ~L(ZvlIZpITS9+n-}aCS(-g{J53LhM3A)9oD>wary9sPdDIOE}fTv_lszJ'
    'EG6g!bcF(X+GxpJQ@GK5{dEp{_m&{(Y(yI$)FOox_sFdfrvd=ao{idx;xs$*d0NE)Dso}I4RS1P7Q#xTb(B?C6xz9?ikfrFJ'
    'OO(;^{z7+4v{LBzhD4Ax;jmOKt@?iir8vh8kaT^;T7r^-S-G41ooePaxCg)pOeFtvv}uy@1cO0V5DCv2E>Zl?*)J=0)kS08J'
    'rTkzeX~D8-HFS5IN69Oz&D&Vci5G+i+ZT>$S)P3016Uhi3-3@=P-=8+K4>xJsDo>#LBc24-$RjR{sH=e=RWnE*0Mft74<Bw-'
    'Mki(mfG97QUW97MtnIHB`L+&ASOCI5{yjk`oN*Lp-?10`FKA)2%#1m1@SvVe(~<d6r*ARf2+y_-Q@+B|$f5t+P|0UL!X5sZh'
    'Bqfm%Vdu*0ZLRi$1|Ba&~A8F$T@a4M*t@)K;YmGHdZ%6w-j4pX_-yYTAqi>KnB4i9M(SGF=L}eSkyOCC%y$Go?k&#%UkF&$&'
    'X1mF1eK30B#VmYH38=;d`CAOSWE1ITz|~`T#FDkC2WZyJS<@tIQlbF--PmDH)`_lUAPlzV7Z6{#ozQ&;ETg_h;nF*M_F<^&<'
    '~1{3^JzLf=n~(eU0EUPM)?(fSr3^C6H=ATl}wFerk99AJi3@WD)@cAv0n1x?$YGO!4r5azJ9!6%wkjqJIG*Zew;B*lZ%r#o='
    'AH4zzJ=Y)EXV3J(1WZM>=ejUJjXlUMU=tZjynI)_n*E#x_bKq1r%tNP;ngeYO5=B_%gi{1eNq_<Qt+scSzUXH9RAgn;>y{72'
    'P}8Q89XXga;tRw*G)i6_s=gzR&R1VKWIpBX_V2OTP;fhwn^xsjFhd>8*$DD1vhN|Ahm7zvK3LS!3b3^;OxT#E#OXdCMa)lP*'
    '=8R7a14~b$*$z6;heT93Y=Tv`%4peB6DvFyNrr6{HC$CEh<{r7#ho(<z*Iku{fz?n8@efTiIXjyxG&6zzn;l)2RcB;s_42WC'
    'xn|tpq+z>nF=dA+I}zPpo!C<DD`p9MlTPFeAqPV^KhPK6MA+_9@Q*mC4Z<h=mb^B(FI-Y#{--f>{cKm6dc#Y71V#DgdB`-Fd'
    '+F5^Bh=a0`v{%b$6Vn`lltm%P<hufAL%ryOaOQiD2_+-+se^EFbsez63NJkv_c8<toKPj15)rRsPIm(GI`84h2xBEsaDb0uE'
    '4TtAC-C-a7k4lcXn_!_J4-bqRhJiwJg&fYPq`UNUopvmd{<m*Ptm#e$GS`*^eC<d(Z})2`1E{;EiC(`fP+B;>|iaZod^;BZ!'
    '2=1SPQdk%G$Ki?84X|Ej(8kvsRNwq3-C3KWRO`>d=*m`n{Y*JivIzgkd4UnaO7K?gf)v;HlLku`)1N}4GM{<<7YICK=gd>E='
    'Q#p{bQ$fFPy=95S$Fa3J`70ZLk^hK#XCq+FxL#XF+kW@<H^&LZi>X=K<>K;v%{C5$DOa4aA>|97kzHVpn3#!Aqkt?bWVWzcq'
    'KJz5KqaOMfLS&(-xzf$DpvdaNpN=RMd(0al@^alPn><|%+r2TCWC^VgBZ@!UOuW;7TsF4%9wf4yIILqT=^+k+Ljsk|Uk3cag'
    'Y%CsekoDPI0y$qFboGOY#Hinl10Ty;yJ>bbRpDuHMYJZFrlQ-B)b9xN!s^UMRyk<2~Ks@3(|B!TkdTIakC`lM$X8vVmFfUg`'
    'F?TWG{Sjl4V`m`PuJ1R^^5}DOy8#_Z2Sjp9S*J9XH4EmI7L*_a%Pv^E;qZNM^;&sE3BXB~1`Ys_NPWEL)QE)^uOFbesa@wcL'
    'moHi<^lGSjs)yvrqVR;QNMA%jbl71)+3J<s~-)H-aaFaeJ3pb}VXk7ArD5sH5<(Q{qDlu4iZ@rEgCtpKKS1~C?Kn|v#RMCfi'
    '`7>pO?=mX{V$dhajq~M!cAA9C3_>0*)(CwXIxhcpz#rl$9_(K-f$()={+*~*?WHQQ3p{I2cYc4dAl?lc80F~@75%{j^g3!yX'
    'kpE>v8h%>sl?&tejMqGHh$;>?*(^i19Z8PygD3$IB|hN$)+0tyl$Gr*1#>xhxz26RdNPtnx3Lfzi(y(hO!_8*J~e}}V_lH24'
    'fFuSCuy?bitlHxfYjj8`fnn-&1G#FKXm|O#W1ji2sY|G_A)l1UVA6M!wEymaPQobCT3jjGbE2#&(&pRt$FKkny*H@>Psajx1'
    'v1C>6RFd^1k6Xl;At&p_Bd37#oS_YbBgXq;*t6j5_O(Wv0C^9sISyR9Y_4a1NpI-e1AiNbeMbfGjEDQZ}}!cydSdMrpMC$xx'
    'OljsPpfEx`Q-o$n6gpf8mMyjb7zlGR+gpS5uVu5&UDDiW1^cUH5`(v=z-GNx#mkg>9gD}z^QPVzq1(=BUbrz0j4yiwd+7BO*'
    'vTkle}$<+v`v~q5q2f0VVc65$E5+Fa-2OJ2tXaV#S1GfJG0ulYNgT}Wey}a%y9H%MQxO@QMW3B2!ab1kL2PP5jzCAr;Ta39h'
    'tO<NI(+9OS_$a%|L-tSZn4s?+5i<<gSSXuP+&aNYcdd*zgP&p1i7)30x<fOMILlQhVVPo1F9v5@>{YuoUdCfZxPJ9^LiO*NA'
    'iZr{7!~53r!37B6oS!O@>~@4Bx|NUB{K~f0v}u9e~Vm05qK8D(12?*d5p0d1O%7OjK&c<=56#kb*vWpLnICjmw>wr1Q$M7t1'
    'Hln7R^GeNo3M!Je`nT>w`Z7=zfA-phL6o7pS~PJjGBnkWD*1D_e)%cE6BRYPnFFk;>cHJvsRCFI$ktc=0j=$e~ZMei03SmN%'
    'Cw)VIVRAODM@BKqA`K{%Iih2-O#MPOeeCk%Ij<;8N#S;W@{plDL-A?=Ec7@V~WDk&1*x}`19zO%Q9lKuG_FEti2O6DWuST7C'
    '4Eu%zBrjVQH0+^Q7NKp#p@-fmUls8#Fs@cf@9=skQxw<x0wEIex1&Ks+<*X`q;=2>LB;-$4*v>hT;`*+Vo~=OTMss}zjAHl`'
    '3PmSIjaxADFQF;%c3p`|QyuLyo-rS-S<(vn=beK+d44id1ymeEj6Go>MlPG<ZffCDr{OI<w>>BwVq^4m(2lIaF)-Thq5^9b*'
    ';b_Y6CNcSKP$0uVe=>98JG0Q`l>~^B#)u(U<K3hk{r)Ey|B5uM<(W0qaZZH;d{0-3BHw-)L1G{hda6<VBsen^>&VB9rcWPAr'
    ';hCF53@I?S#yzm#vCO4wucc<JPN)SqMf_37+R>u$BpfGFVPoP??e#?D2U&;Pn(zxC1o;Hb0<1qfNA1HJ0-Z^rrTwPfm+tp>m'
    'dUViP7eK*Am|JK{|W_VUVYH4lu&-6v{(QHxv+!ps#f46fS*p_6vAo_u=@j_+N0u8321zP*GZ4bhyeOl`GV*nny^j3j>4*My-'
    'bK9j_3NSo?p+P|~EA@&5ow*`zpP^^$u$FaME)!zl;Qs={`4WjTTozTwA6B&sJ&5RZ}Un$}FgaCSRclU1f*%yM@13+PZ)*#2d'
    '>yQzZmv`cY{sea<=w5E{^F|EkM!GuDUajbo(wsD>{scJg!3I#S)$)zbJNJ%fRq-KFjqP;%D*Sr3?IgS4E$>?%jTSQ_i@MYkQ'
    '`<}-(#&%=_;W;2j2l~<HJoI&F<=z=n@cF#!FGv-O2tnX{BJLiD72<!WmAHY2`$8pjSYx@_kurff&^_`i7mE^2Jez^p=;XzhL'
    '=1ZU_EwYkW9T}QR~UGB#Ap&F8bgNbN@aPkj)UJcjD8Z$g_G07`pJ5A`@SyaC!k;#?$Yp_FmY?elspPl5zm?fU4zfPfaSuX0O'
    'zU3^CN0&VkE@fN}nTwA@Yz9g!G<D8wv|kzbD$=;w%l(@I1vk}^q`J`6H+98iU&un~5^2tPg82ucjLve1(>fpi+Il({28fZ;!'
    'lOiA|(tLOV#%&WV14SH6Ap-934+bSO2=QpM!L4>J5?X_Lb6f+=8sEBq+G6o4>QES<A!><guLy+PR)5#E4-v}Z<98nu;ux4=6'
    'K$<X(4LF<`QXE#u5D65#pwOR{6<j8X5jDv~c;bJd*ra@KK!r|Gd2>D2Jl0vg@nu~k?n}w)o%MDz7V?DZ4CI4lhB7$3qq{956'
    '>ocssF`W-#HN@2n(2}fy%;v6<6cw-drlr~-&<;Q!`~z9F^!4J7r#?0_AF^vfjue&ki!~S>daTdu4ih;qIV3X(HIt7001w2t^'
    'C*FuG8lrs`Vp{n^xAav<)s-eLHdavN3lhv6HCzec9P=GVb849H72f&oy45sV4}7pO4?s<J~3mQ^zL0YAZhwjP!W-byYURiCW'
    'r;`%<e3!y~ZrBBjuE@BI6+?LP>~4h0BsP~{?F5B)kmC}C@}SeNFNON_sq0ASuXaCGGEZ~&#bz)Qn=%DzR>rEdwx_tda@Ev$i'
    'IiR@J>tUOT6M>gNn`C<ig5|C7K`e}x5D+AGC`!%@g1p(K__sU((n=La^h3>ue$;l^^eI!td^~^B29AF_j2>c8TCIhjlw+6oi'
    'KQgPrqUx#0vtqnnC~X3GdivKHJUlHDb*56Dd?|^5D>o5KspCm1S(?=0NHYn-w*juzO92C~C_wX8JIf#<m9m7v&=7jCzQN(0U'
    '(mmxnEtd)xVzq}GpZhZRdO~z?}t~~^D#g3+80qeF1(L5=K121oRIq2_l+D3SkoDQ@jOh!Dw>*>fmkAU8+>t)xT65U`JY;Yu>'
    ';PXb5arkmzp?UG>`eC{FI9@LDp8NeRQYNlJ>Ec4x`kw>$L+D(g>itCL&GS^+Vahg-{pnal|CG?U8_8Nw27(lR0-p*q@5qKi7'
    '{=^P#V7s^tdaOn%!~uG%*eCuEhov*?jpYeM1)tY|_KP<i=^U%5K*+O-5_B}wN)_+|q~ZC-Y{)j}Fgj2cUnlC>nGR#@wpf+1E'
    'D?vOE6kq|9=#}uUW6cYr;EZJC5q1~xJR}r!|Yi{t4<9^p;WO^-kmbmu$aULC%{H1TEQ>%wN$#apx+W>MM4eLV}G;Icc%{hT<'
    '+$6<y!Y3qc0YVDzCxrb5CnavjY-_VKZDm`c#lbLWp7$tTC<*ansx7}TMl|C=I7&>8Mg-b;Mu5TFUja@0Iugqa;nuJFFerk;^'
    'z<;fzO5!3p`vv4HQP?&20IZfzUL|_-O4*do0vCKOn`ApS9IY4=jW8)?R{A`dxKRjrgFUKlX&%8^0!s3U-0i(+NhfTLDAU<e6'
    '<XxfFW#EDH##jvYgS>A7Z&bPUtNCm;Lod;c3*;YYJrzmw;#KdbqwpbJ3Iw9J!Vlt>0I-wiC^H-G$uFt$n0La~0{6lQBg*`Db'
    '|!LI$U$S0PrRXV~CO;Anee7KA>)*yCJ%Vuxgy`zEPkhO3}6>s@zATf{oYK3E!!)7&n6U{XxPPHkd(4{>>?bUJa&8xGiGEcUX'
    'y1`0NO!o=9)jJ?Qw(f_Qk(Y_v)*WO7;tO4p(sEkkH?aEUl>c8A~c$chDG}~H9cJa>)0e-7=+!~iQpLJ9W(XL5HtD5C3j}(&G'
    'Pbr#)$UHtur~s`}+x_{xLHlpN9!;&0YH)AgOF1lbgrLX#&j(DGetIsxtGu5kgy;I8=(qog7QsUpszsRF_%B2Ij!uA-@R&nH^'
    '-QK4!F6o%B70OzMt9}l_p7;YWNt{IIgM+NEIR^)PF1NqMiw>mY#g_tKP72)+`@iI!&dJw&rkh#8`lTfM2dryY$HG5i;ma{jZ'
    'zx;JoZ=!BM70Ay0+|vLg6NnnRW(7oj*J|n=eSbKZ7QbGK1m8^PN8CI#v&F*og`f=;5$tC4&cn4SznlEqe|wj)cmhB38xTK%)'
    '^dsc9o?y-fWC9{6tU))jw35G6`ZgTb_%XQP41R^$9JLF^*^?-{VXT=x#E_G)-G696;L<I{?^E9PNH>BdDRR9(}#OEE%!>?-^'
    'DIFu4xQlKEQ%=x$}gj8iX8klwUwJabJHl}&kcfat=mziK-nPR?XM!Nb$uGBa7j*^GCz5qnfX~1SMXb7I56TH!JkDhgn0xn+?'
    'WBvJ*$fxeTg#9StaxXh>$CX{^mg51VQ#5^IcRP9Ziiq&;?Zg-(I%)O?y`EeW@HplJELz3~ja?$gGhlw?^VBRO-t)1%3l#p~$'
    '*^W??~UNBT9?>&DMPa8sHWjFI$xK;e1sO@{nwb;$WWf=GZ0$Q869s<#O@oM?RiRq^09#jGK<uy@i|**x;fO%E<I6;s#{FQ#y'
    'X9G!r0;V``%i9iv=TweJm+u727$#xq`yv&KAa3u2=M84+HTa(>g5!R8G8F!`@0%y?t#T=NwoHT5zZv2H+gZRc6=BrGgJGpd<'
    '7rd~sQY$G<aQ)G#1y5g`hr47>D>78YWHm$LgLdhqm7(4jgE21W8>zr&&Z(HCl<oDNHe!7^x_@omexioGRawO;tUd}8)g`c5)'
    '`c!V&;e0}sHT^GYG#T4LX4)of5X&f_EFDBZvhB%((1sT+MweQg9c032xRSWk&_+GMuH_ZqO=ry*cO*+BH$`EyTvDy2I`{v;F'
    'VHxiLN&`3V&B*3eyb!;9b2z=Ep~k(*XG3TtCO7@n;I*xrbbRF6$r?Oo<piAm6;=tHMSS39y^^nXJO)46aZn>c17)^w3c>iOH'
    'OhbceUcuNS1NS(@3k&fS*5Bn2<$-cG@PVOhuAc_3@%~9PIV~eRr&-)&m3`dgoQRSh5@xv2Pvh@nhC%4fzdA#mimE;fVOMdXZ'
    'woabF5Czh_;XySrCz8%6bulK1(HH9;AM{G|C}Dd~w~pAYlufKLkOry%{!z@ScEcvhbN(Ujn-iZdU|aO=l`7|28fD`Cct!sdO'
    '6!YG9CJSf*DNZKP*YWp1j!ZzL7^B|UCJaPNe3-?8ctW?=dlZOj8q-%-z%y4@cHM0KjXG2bRK10Ea<4ctoy7YD7iy(UISQXcs'
    'VOe{u|f+|cxmJ=jsO%R$nsLg;F#w1I)P8^&H^_{sN{R6~*g3h1|(Whm1FBtv@uEBR@64VS(H$va>*5t}CiB!E%j1R{N=?eq5'
    'WF-*0)RW=HUzzhuC1Sva0Mc@d0|;yap}v7_O`YzE)=P~gOdeu4vey4NKi@XqQ{zvVTb-6-<+GMZR7IIBw~1W5#3ay{Wp9_v;'
    'qi3=#i>^3zQ6hI8(G@3jo<QoK#k=`oTBNG=*P{o^JyoRCzC^kf6k$$RrHxXWn6WjGZ`g?x4R|Zwyk@4Tj<hJl6KLghts{5Eg'
    '`O22vsRZ9RZV$KsxV;*n7?KmU6DewxvA1@<?TS*N6IaMk0tccROnBnt^dR_5ghwEEWkYichi{^aD3O@h&8n(N`e1I0wgfWQl'
    'F_e5y3Vnf(1?U6C%*C^~-qkht*#d|WPW+RF}3^0PBPxER0J*Q-XJ0nSL;38uQ!)N`{<s<^&E_i%X=xzG=E)7~ei*Fn_ChNek'
    '3v+G|dbeD#aK&^nW1{vjo+pWj<)6e*`tqR-{-<V)4%C<#{r0Af1hM;Mg@>`<6{e_uSp6tfAL+Zl+V{koP??%|N?&qY({iioq'
    'dAavH6jbOUi)@I~>wCw-(JJ5M>9>}*BMt&f&SNyWmmT1hjrmu@pbTcYWw1?$*g!A&hUmf)8fr3Souwv-iKxN4flGS8+JuJRL'
    'D)pYAFDzbcm4sZ>{A3tpU{i*U^-W@<tYiDqxZEL!D?dEXSp&UI;tAwV-7@Wvu0-Ok<x9R3RW30DLo}aB5Twke*;62ARcNJCE'
    '#gh$zH@UTg8yGu(XYr{@eCDPbro)B{v$!uRM{kXg)M?eiOW#q>m}sGH%M74wzukpX+kV@M}01_Ysmi)!Gh?Afln4R8qp~n#v'
    'yztYUt*z?<VOWWe@yb0wL@8L-3jCLz$8O*k<vwgwdXsfx$JO6=cPJP|Ry^QE`+&pWL^7)4S`@PPyl(cKq3L+7QwBHCaQ17JJ'
    'E#-o^rYm^ZL<Oz6&EZ#qB0)-DTk#m`X5r=PI=b0@y0$BH0N#`S!F$IjPoKr8J&>J(S8#md@_k)@Y|Eg9&_;?9K&iMD(WO|B_'
    '2+Zx7g4N!OP@=zsDYrqPN#NJff=wloWWom~gk?LttX;3gmsRrTrBv*-E9@O8=4N(r)>;^wkn8d3{1aFgN+^{F|NkV^(io_8R'
    'ZFPL(3P!hs9LZm?-C=Jw6(_A5nwwsSPe#cIt+J?hg95HSnU5>vGD@re-8(H@!$w$WG5#xhGjGn43BGNZ)|GRrs10UV09rprL'
    '>g!@fsb{6$|K`s0>~Y(bbnd@I*rGY(_K>tFmM-&ZIsNXpT8jS8~;MTah+jY3t%er;^S*KV<c}PyhIqgXQy4(-L#OI26()t0$'
    '=L9_Rd{#WzG~{o~R;f2b=cYQSHD<k9Ahyes5soeK61j8iYP{iZIda+_RNmAA^)IfhTWenh_1e94e&+R5s_Vf{>0di=pP1hp8'
    'iA#e($*9Ze&C9w9etj|Lc6o|(3j(`-BKVsD=EjaA9T%&4a%INGZ`{>oJw<Cz}ve0Zr&UR$Ctxt1WN*vTy4UPaLMoQw4N??*J'
    ';97;^6J&){uwiu~bam_Otq<a;=i-k}1Ofr}Qhlli;=;?#HBOYwi0bp-Aj@|w4W0Qie#O_t3UJ+D0T2?JA5N>LG0+`R<KX}X7'
    'kHjtB<AP`2ALs;#Y>Jgi>}6h(SfgGdUI$M#Q$F%R;@i5(EQ+ta}myDl<^h*Fgg0P<%-UyT9%G;a_mjGVpGq&)8hzjAGbFsfg'
    'GA-ENKmTJN;W+O3;4IuudEtN!idW@gd4_N1kmRlxmDhQ<|9T0Th;ZBjKPG%g6DTQ;WbsweUjzkGWWn00000a_tic7Uvyg00G'
    'va0_o=lbAA)PvBYQl0ssI200dcD'
)


if __name__ == '__main__':
    main()
