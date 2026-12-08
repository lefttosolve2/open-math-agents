"""Desk ALPHA-1 (20261207) -- the anti2-corner DOWN-EXIT branch: proof rig.

THEOREM UNDER TEST (memo TO WER-ALPHA1-20261207):
  Corner window:  D = {a perp b} ideal of P, C = P\{a,b} an up-set, C != 0,
                  A = e(P\a) = B = e(P\b),  e = e(P) = A + 4c,  c = e(C),  mu = 3(A+2c).
  Master count (Lemma Z): for minimal a perp b, C = P\{a,b},
      alpha(L) = firstpos(up a  in C)   (|C| if empty)
      beta(L)  = firstpos(up b  in C)
      N_P(a<b) = SUM_L [ (w+1)(beta+1) - w(w+1)/2 ],   w = min(alpha,beta)
               >= e(C),  with equality  <=>  beta(L) = 0 for all L  <=>  b < C.
  Corner theorem:  lam_Q(a,b) = (N + A + c)/mu  =>  lam_Q(a,b) = 1/3 <=> N = c
                   and  lam_Q(a,b) = 2/3 <=> N_P(b<a) = c ;  both force
                   (b<C or a<C) => e = 2c  against  e = 5c.  Both exits dead.

Faces (all numbers printed here, GP841):
  V1  brute force (permutations) vs DP for e and every N, all posets n<=6
  V2  Lemma Z counting identity vs direct DP counts, all minimal-pair windows n<=7
  V3  equality characterization N == e(C) <=> y < C (same census as V2)
  V4  corner census |P|<=PMAX: count, per-step firing counts, lam_Q(a,b) histogram,
      the strict two-sided inequality c < N < A+3c (the machine face of "both exits dead")
  V5  hypothesis sensitivity: 2-antichain windows at n<=7 whose (a,b)-down-exit fires
      numerically (lam_Q(a,b) = 1/3) -- how many are corners, how many have b < C
Usage: python w16_alpha1.py [PMAX]      (default 8)
"""
import sys, os, time, json, struct
from fractions import Fraction
from itertools import permutations

import w15r2_quant2 as W                    # primitives, validated in V1 below

BIN = W.BIN


# ---------------------------------------------------------------- own counting
def le_list(rows, C):
    """All linear extensions of the induced subposet on the up-set mask C.
    Returns (elements, list of tuples of GLOBAL indices)."""
    n = len(rows)
    el = [i for i in range(n) if C >> i & 1]
    m = len(el)
    pos = {v: k for k, v in enumerate(el)}
    pred = [0] * m
    for k, v in enumerate(el):
        r = rows[v]
        while r:
            bb = r & -r
            j = bb.bit_length() - 1
            r ^= bb
            if C >> j & 1:
                pred[k] |= 1 << pos[j]
    out = []

    def rec(chosen, seq):
        if len(seq) == m:
            out.append(tuple(seq))
            return
        for k in range(m):
            if not (chosen >> k & 1) and (pred[k] & ~chosen) == 0:
                rec(chosen | (1 << k), seq + [el[k]])
    rec(0, [])
    return el, out


def upper_in_C(rows, C, x):
    """mask (over global indices) of elements of C strictly above x."""
    n = len(rows)
    u = 0
    for j in range(n):
        if (C >> j & 1) and (rows[j] >> x & 1):
            u |= 1 << j
    return u


def alpha_beta(ext, C, U):
    """firstpos of U in each extension (|C| if U empty). 0-based."""
    if U == 0:
        m = len(ext[0]) if ext else 0
        return [m] * len(ext)
    return [next(i for i, v in enumerate(L) if U >> v & 1) for L in ext]


def lemmaZ(rows, a, b, C):
    """count-side values: c, N(a<b), N(b<a), e, A, B  (all by the counting identity)."""
    el, ext = le_list(rows, C)
    m = len(el)
    Ua = upper_in_C(rows, C, a)
    Ub = upper_in_C(rows, C, b)
    al = alpha_beta(ext, C, Ua)
    be = alpha_beta(ext, C, Ub)
    c = len(ext)
    Nab = Nba = e = A = B = 0
    for k in range(c):
        u, v = al[k], be[k]
        w = u if u < v else v
        M = v if u < v else u
        Nab += (w + 1) * (v + 1) - w * (w + 1) // 2      # a before b
        Nba += (w + 1) * (u + 1) - w * (w + 1) // 2      # b before a
        e += (w + 1) * (M + 2)
        A += v + 1
        B += u + 1
    return dict(c=c, Nab=Nab, Nba=Nba, e=e, A=A, B=B,
                al=al, be=be, m=m, Ua=Ua, Ub=Ub)


def below_C(rows, C, y):
    """y < every element of C (C nonzero)."""
    n = len(rows)
    return all(rows[j] >> y & 1 for j in range(n) if C >> j & 1)


# ---------------------------------------------------------------- V1 primitives
def V1(NMAX=6):
    t0 = time.time()
    bad = tot = 0
    for n in range(1, NMAX + 1):
        for rows in W.read_bin(n):
            Eb, Nb = W.brute(rows)
            Ed, Nd = W.pair_counts_scatter(rows)
            tot += 1
            if Eb != Ed or Nb != Nd:
                bad += 1
                print("   V1 MISMATCH", n, rows)
    print("V1 brute-vs-DP: posets %d  e/pair mismatches %d  t=%.1f" % (tot, bad, time.time() - t0))
    return bad == 0


# ---------------------------------------------------------------- V2/V3 Lemma Z
def V2V3(PMIN=3, PMAX=7):
    t0 = time.time()
    st = dict(pairwin=0, mism=0, eqZ=0, eqBelow=0, eqBad=0, bothBelow=0,
              AeqB=0, corner=0)
    for n in range(PMIN, PMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            F = W.efilt(rows)
            E, Nmat = W.pair_counts_scatter(rows, idl, e, up)
            mins = [i for i in range(n) if rows[i] == 0]
            for a, b in permutations(mins, 2):
                if a > b:
                    continue                     # unordered pair, both directions below
                C = full ^ (1 << a) ^ (1 << b)
                if C == 0:
                    continue
                z = lemmaZ(rows, a, b, C)
                st['pairwin'] += 1
                # direct values
                Ad = F[full ^ (1 << a)]
                Bd = F[full ^ (1 << b)]
                cd = F[C]
                ok = (z['e'] == E and z['A'] == Ad and z['B'] == Bd and
                      z['Nab'] == Nmat[a][b] and z['Nba'] == Nmat[b][a] and z['c'] == cd)
                if not ok:
                    st['mism'] += 1
                    print("   V2 MISMATCH", n, rows, a, b, z, (E, Ad, Bd, cd))
                # V3 equality characterization, both orientations
                bC = below_C(rows, C, b)
                aC = below_C(rows, C, a)
                eqab = (z['Nab'] == z['c'])
                eqba = (z['Nba'] == z['c'])
                if eqab:
                    st['eqZ'] += 1
                if bC:
                    st['eqBelow'] += 1
                if eqab != bC or eqba != aC:
                    st['eqBad'] += 1
                    print("   V3 EQ MISMATCH", n, rows, a, b, eqab, bC, eqba, aC)
                if aC and bC:
                    st['bothBelow'] += 1
                if Ad == Bd:
                    st['AeqB'] += 1
                if Ad == Bd and E == Ad + 4 * cd:
                    st['corner'] += 1
        print("  V2/V3 n=%d  pairs %d  mism %d  eqZ %d  belowC %d  t=%.1f"
              % (n, st['pairwin'], st['mism'], st['eqZ'], st['eqBelow'], time.time() - t0))
    print("V2 Lemma Z: minimal-pair windows %d  value mismatches %d" % (st['pairwin'], st['mism']))
    print("V3 equality: N==e(C) count %d ;  y<C count %d ;  equivalence violations %d ;"
          "  both-below %d" % (st['eqZ'], st['eqBelow'], st['eqBad'], st['bothBelow']))
    print("V2/V3 prism: A==B pairs %d ; corners (A==B and e==A+4c) %d  t=%.1f"
          % (st['AeqB'], st['corner'], time.time() - t0))
    return st


# ---------------------------------------------------------------- V4 corners
def V4(PMAX=8):
    t0 = time.time()
    st = dict(win2=0, anti2=0, corner=0, s_i=0, s_ii_dn=0, s_ii_up=0,
              strict_both=0, belowC_b=0, belowC_a=0, naive=0, mixok=0, twin=0)
    hist = {}
    perlevel = {}
    faces = []
    for n in range(3, PMAX + 1):
        cntn = 0
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            F = W.efilt(rows)
            E = e[full]
            ups = W.upsets(rows, up)
            local = []
            for C in ups:
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count('1') != 2:
                    continue
                st['win2'] += 1
                a, b = [i for i in range(n) if D >> i & 1]
                if (rows[a] >> b & 1) or (rows[b] >> a & 1):
                    continue
                st['anti2'] += 1
                A = F[full ^ (1 << a)]
                B = F[full ^ (1 << b)]
                c = F[C]
                if not (A == B and E == A + 4 * c):
                    continue
                st['corner'] += 1
                cntn += 1
                local.append((rows, C, a, b, A, B, c))
            if not local:
                continue
            # one DP for N on P and one on Q for this poset's corners
            Ed, Nmat = W.pair_counts_scatter(rows, idl, e, up)
            for (rows2, C, a, b, A, B, c) in local:
                N = Nmat[a][b]
                Nb_a = Nmat[b][a]
                mu = E + A + B + 2 * c
                lam = Fraction(N + A + c, mu)
                lam2 = Fraction(Nb_a + B + c, mu)
                hist[str(lam)] = hist.get(str(lam), 0) + 1
                # step (i): gap-0 bound
                if N >= c:
                    st['s_i'] += 1
                # down-exit instance (lambda 1/3) / up-exit instance (lambda 2/3)
                if lam == Fraction(1, 3):
                    st['s_ii_dn'] += 1
                if lam == Fraction(2, 3):
                    st['s_ii_up'] += 1
                # strict two-sided: c < N < A + 3c
                if c < N < A + 3 * c:
                    st['strict_both'] += 1
                # equality-case structure
                if below_C(rows, C, b):
                    st['belowC_b'] += 1
                if below_C(rows, C, a):
                    st['belowC_a'] += 1
                # mixture identity cross-check against Q's own DP
                Q = W.insert_below(rows, C)
                EQ, NQ = W.pair_counts_scatter(Q)
                if EQ == mu and NQ[a][b] == N + A + c and NQ[b][a] == Nb_a + B + c \
                        and NQ[a][b] + NQ[b][a] == EQ:
                    st['mixok'] += 1
                else:
                    print("   V4 MIX MISMATCH", n, rows, C, a, b, (EQ, mu), NQ[a][b], N + A + c)
                # naive?
                cl = W.classify(Q, want_pairs=True)
                if cl['grid']:
                    st['naive'] += 1
                    print("   !! NAIVE CORNER", n, rows, C, a, b, str(lam))
                tw = (rows[a] == rows[b] and up[a] == up[b])
                if tw:
                    st['twin'] += 1
                if len(faces) < 12:
                    faces.append(dict(n=n, P=list(rows), C=C, a=a, b=b,
                                      A=A, B=B, c=c, e=E, N=N, lam=str(lam)))
        perlevel[n] = cntn
        print("  V4 n=%d corners %d  t=%.1f" % (n, cntn, time.time() - t0))
    print("V4 CORNER CENSUS |P|<=%d: 2-antichain windows %d (antichain D %d)"
          % (PMAX, st['win2'], st['anti2']))
    print("V4 corners %d ; lam_Q(a,b) hist %s" % (st['corner'], hist))
    print("V4 step(i) N>=c fires %d/%d ; step(ii) lam=1/3 (down-exit) %d ; lam=2/3 (up-exit) %d"
          % (st['s_i'], st['corner'], st['s_ii_dn'], st['s_ii_up']))
    print("V4 strict c < N < A+3c : %d/%d ; b<C %d ; a<C %d ; naive corners %d ;"
          " mixture identity %d/%d ; literal twins %d"
          % (st['strict_both'], st['corner'], st['belowC_b'], st['belowC_a'],
             st['naive'], st['mixok'], st['corner'], st['twin']))
    print("V4 per level %s" % json.dumps(perlevel, sort_keys=True))
    return st, perlevel, faces


# ---------------------------------------------------------------- V5 sensitivity
def V5(PMAX=7):
    """All 2-antichain windows: where does the (a,b) pair actually sit?  Is the
    down-exit value 1/3 reachable at all, and does the corner arithmetic alone
    exclude it?"""
    t0 = time.time()
    st = dict(win=0, lam_dn=0, lam_up=0, lam_mid=0, dn_corner=0, dn_belowC=0,
              corner=0, corner_nondn=0)
    for n in range(3, PMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            F = W.efilt(rows)
            E = e[full]
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count('1') != 2:
                    continue
                a, b = [i for i in range(n) if D >> i & 1]
                if (rows[a] >> b & 1) or (rows[b] >> a & 1):
                    continue
                st['win'] += 1
                z = lemmaZ(rows, a, b, C)
                A = F[full ^ (1 << a)]
                B = F[full ^ (1 << b)]
                c = F[C]
                mu = E + A + B + 2 * c
                lam = Fraction(z['Nab'] + A + c, mu)
                iscorner = (A == B and E == A + 4 * c)
                if iscorner:
                    st['corner'] += 1
                if lam == Fraction(1, 3):
                    st['lam_dn'] += 1
                    if iscorner:
                        st['dn_corner'] += 1
                    if below_C(rows, C, b):
                        st['dn_belowC'] += 1
                elif lam == Fraction(2, 3):
                    st['lam_up'] += 1
                else:
                    st['lam_mid'] += 1
                if iscorner and lam != Fraction(1, 3):
                    st['corner_nondn'] += 1
    print("V5 2-antichain windows |P|<=%d: %d ; lam_ab=1/3 %d ; =2/3 %d ; other %d"
          % (PMAX, st['win'], st['lam_dn'], st['lam_up'], st['lam_mid']))
    print("V5 corners %d ; corners with lam!=1/3 %d ; lam=1/3 windows that are corners %d ;"
          " lam=1/3 with b<C %d   t=%.1f"
          % (st['corner'], st['corner_nondn'], st['dn_corner'], st['dn_belowC'],
             time.time() - t0))
    return st


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    t0 = time.time()
    ok = V1(6)
    if not ok:
        print("PRIMITIVE VALIDATION FAILED -- stop")
        return
    v23 = V2V3(3, min(PMAX, 7))
    v5 = V5(min(PMAX, 7))
    v4, perlevel, faces = V4(PMAX)
    out = dict(PMAX=PMAX, V2V3=v23, V4=v4, V5=v5, perlevel=perlevel, faces=faces,
               seconds=round(time.time() - t0, 1))
    path = "w16-alpha1-%d.json" % PMAX
    with open(path, "w") as f:
        json.dump(out, f, indent=1, default=str)
    print("JSON %s ; total t=%.1f" % (path, time.time() - t0))


if __name__ == "__main__":
    main()