"""Desk T stroke sweep (20261208) -- SHAPE-Q2 + antipodality + augmented ledger over ALL
ac-twin windows at |P| <= 10 (own enumeration from the fence bins, as desk R's F5).

GP841: every number printed by THIS rig.  Primitives dp_all/read_bin/up_masks READ-ONLY from
w18_rgamma.py.  Own C1 test: e = 2E + 12c and kap_a=kap_b=kap_c (desk Q's convention
kap = [A_a-2E_bc, A_b-2E_ac, A_c-2E_ab], E = [E_ab,E_ac,E_bc]).  Integers only.
Runs ONE process; writes only w33_sweep.py + w33-U8-OUTPUT.txt.

FACES (printed per depth n, then totals)
  S0  ac-twin scan: windows / ac-twins / C1 / |A|>=2 / SHAPE-Q2 counterexamples
      (C1 & |A|>=2 & (B<>0 or Cp<>0))
  S1  LEMMA T2 antipodality at C1 ac-twins: windows with EXACTLY ONE of B,Cp nonempty
      (prediction: 0), broken down by (X1)(X2)(Min&A nonempty) hypotheses
  S2  LEMMA T1 sign face at C1 ac-twins with Min(B)=Min(Cp)=empty and Min&A<>empty:
      per m in Min&A: d1 = e(b,m)-e(a,m), d2 = e(b,c,m)-e(a,c,m);
      predictions per (B,Cp) cell; violations; and the balance sum(d1) == -3 sum(d2)
  S3  augmented ledger  12c >= F  (F = 6q+18*S0 + sum_x(2q+4*Sx) over the j=0 minima,
      2q+4*Sx over the j=1 minima, S_x = sum over minima of P\\{x,y} of e(C\\{y,m}))
      -> violations, and G = 12c - F census; saturation (G=0) by cell
  S4  the twin-side book  12 m3 >= 30 P2 + 4 T1'  (twins with (X1)(X2)), violations,
      min ratio m3/P2 (P2>0), G=0 census
Usage: python w33_sweep.py [maxn]
"""
import sys, os, time
from itertools import combinations
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18


def pop(m):
    return bin(m).count("1")


def bits(m):
    out = []
    while m:
        b = m & -m
        out.append(b.bit_length() - 1)
        m ^= b
    return out


def sweep(n):
    rows_iter = w18.read_bin(n)
    tally = Counter()
    ex = []
    t0 = time.time()
    for rows in rows_iter:
        if not rows:
            continue
        e, idl, up = w18.dp_all(rows)
        full = (1 << n) - 1
        Mn = [i for i in range(n) if rows[i] == 0]
        if len(Mn) < 3:
            continue
        for tri in combinations(Mn, 3):
            a, b, c = tri
            C = full ^ (1 << a | 1 << b | 1 << c)
            ua, ub, uc = up[a] & C, up[b] & C, up[c] & C
            if ua != uc:
                continue
            tally["tw"] += 1
            Dm = 1 << a | 1 << b | 1 << c
            Wa, Wb = C ^ ua, C ^ ub
            A = Wa & Wb
            B = Wa & (C ^ Wb)
            Cp = Wb & (C ^ Wa)
            OUT = C & ~(Wa | Wb)
            Aa, Ab, Ac = e[full ^ (1 << a)], e[full ^ (1 << b)], e[full ^ (1 << c)]
            Eab, Eac, Ebc = e[full ^ (1 << a) ^ (1 << b)], e[full ^ (1 << a) ^ (1 << c)], \
                e[full ^ (1 << b) ^ (1 << c)]
            cc = e[C]
            eP = e[full]
            is1 = (eP == 2 * (Eab + Eac + Ebc) + 12 * cc) and \
                  (Aa - 2 * Ebc == Ab - 2 * Eac == Ac - 2 * Eab)
            if not is1:
                continue
            tally["c1"] += 1
            a2 = pop(A) >= 2
            if a2:
                tally["a2"] += 1
            if a2 and (B or Cp):
                tally["shapeviol"] += 1
                ex.append(("SHAPE-Q2", n, rows, tri, pop(A), pop(B), pop(Cp)))
            # minima layers
            MinC = [y for y in bits(C) if rows[y] & C == 0]
            MinA = [y for y in MinC if A >> y & 1]
            MinB = [y for y in MinC if B >> y & 1]
            MinCp = [y for y in MinC if Cp >> y & 1]
            MinOUT = [y for y in MinC if OUT >> y & 1]
            m = [0, 0, 0, 0]
            for y in MinC:
                m[pop(rows[y] & Dm)] += e[C ^ (1 << y)]
            m0, m1, m2, m3 = m
            # T2 cell face
            if bool(B) != bool(Cp):
                tally["one"] += 1
                if not MinB and not MinCp and MinA:
                    tally["one_with_X1X2_MinA"] += 1
                    ex.append(("ANTIPOD", n, rows, tri, pop(B), pop(Cp), len(MinA)))
            # T1 sign face
            if (not MinB) and (not MinCp) and MinA:
                cell = (bool(B), bool(Cp))
                tally["t1windows"] += 1
                d1s = d2s = 0
                ok = True
                for mm in MinA:
                    ea, eb = e[full ^ (1 << a) ^ (1 << mm)], e[full ^ (1 << b) ^ (1 << mm)]
                    eac, ebc = e[full ^ (1 << a) ^ (1 << c) ^ (1 << mm)], \
                        e[full ^ (1 << b) ^ (1 << c) ^ (1 << mm)]
                    d1, d2 = eb - ea, ebc - eac
                    d1s += d1
                    d2s += d2
                    if cell == (False, False) and (d1 or d2):
                        ok = False
                    if cell == (True, False) and not (d1 > 0 and d2 > 0):
                        ok = False
                    if cell == (False, True) and not (d1 < 0 and d2 < 0):
                        ok = False
                    tally["t1signs_%s_%s_%d_%d" % (cell[0], cell[1],
                          (d1 > 0) - (d1 < 0), (d2 > 0) - (d2 < 0))] += 1
                if d1s != -3 * d2s:
                    tally["t1balance_fail"] += 1
                if not ok:
                    tally["t1viol"] += 1
                    ex.append(("T1", n, rows, tri, cell, d1s, d2s))
            # augmented ledger
            F = 0
            S0t = 0
            Tfull = 0
            P2 = 0
            for y in MinC:
                db = pop(rows[y] & Dm)
                q = e[C ^ (1 << y)]
                if db == 0:
                    S0 = 0
                    for z in bits(C ^ (1 << y)):
                        if rows[z] & (full ^ (1 << y)) == 0:
                            S0 += e[C ^ (1 << y) ^ (1 << z)]
                            if A >> z & 1:
                                P2 += e[C ^ (1 << y) ^ (1 << z)]
                    S0t += S0
                    F += 6 * q + 18 * S0
                    for x in (a, b, c):
                        Sx = 0
                        for z in bits(C ^ (1 << y)):
                            if rows[z] & (full ^ (1 << x) ^ (1 << y)) == 0:
                                Sx += e[C ^ (1 << y) ^ (1 << z)]
                        Tfull += Sx
                        F += 2 * q + 4 * Sx
                elif db == 1:
                    xs = bits(rows[y] & Dm)[0]
                    Sx = 0
                    for z in bits(C ^ (1 << y)):
                        if rows[z] & (full ^ (1 << xs) ^ (1 << y)) == 0:
                            Sx += e[C ^ (1 << y) ^ (1 << z)]
                    Tfull += Sx
                    F += 2 * q + 4 * Sx
            G = 12 * cc - F
            tally["led_windows"] += 1
            if G < 0:
                tally["led_viol"] += 1
                ex.append(("LEDGER", n, rows, tri, 12 * cc, F, G))
            tally["G_min"] = min(tally["G_min"], G) if "G_min" in tally else G
            tally["G_zero"] += (G == 0)
            if ua == uc and not MinB and not MinCp:
                tally["s4_twins"] += 1
                # LED-T: 12 m3 >= 30 P2 + 4 MB  with 4 MB = 4*Tfull - 12 P2 (Tfull = 3 P2 + MB)
                if 12 * m3 < 18 * P2 + 4 * Tfull:
                    tally["s4_viol"] += 1
                    ex.append(("S4", n, rows, tri, m3, P2, Tfull))
                if P2:
                    r = Fraction(m3, P2)
                    tally["s4_minratio_n"] = r.numerator
                    tally["s4_minratio_d"] = r.denominator
                    if "s4_ratio" not in tally or r < tally["s4_ratio"]:
                        tally["s4_ratio"] = r
                if bool(B) or bool(Cp):
                    tally["s4_proper"] += 1
                    tally["s4_proper_G0"] += (G == 0)
                    if a2:
                        tally["s4_proper_a2"] += 1
    print("n=%-2d  tw=%-8d c1=%-6d a2=%-5d SHAPEviol=%-3d one=%-4d oneX=%-3d "
          "t1w=%-6d t1viol=%-3d balfail=%-3d ledviol=%-3d Gmin=%-6d Gzero=%-6d "
          "s4twin=%-6d s4viol=%-3d s4proper=%-4d s4propera2=%-3d ratio=%s  (%.1fs)"
          % (n, tally["tw"], tally["c1"], tally["a2"], tally["shapeviol"], tally["one"],
             tally["one_with_X1X2_MinA"], tally["t1windows"], tally["t1viol"],
             tally["t1balance_fail"], tally["led_viol"], tally.get("G_min", 0),
             tally["G_zero"], tally["s4_twins"], tally["s4_viol"], tally["s4_proper"],
             tally["s4_proper_a2"],
             str(tally.get("s4_ratio", "-")), time.time() - t0))
    for k in sorted(tally):
        if k.startswith("t1signs_"):
            print("      %s : %d" % (k, tally[k]))
    for t in ex[:8]:
        print("      EX %s" % (t,))
    return tally


from fractions import Fraction


def main():
    maxn = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    tot = Counter()
    for n in range(4, maxn + 1):
        t = sweep(n)
        for k, v in t.items():
            if k.startswith("G_min") or k.startswith("s4_minratio") or k == "s4_ratio":
                continue
            tot[k] += v
    print("TOTAL |P|<=%d: tw=%d c1=%d a2=%d SHAPEviol=%d one=%d oneX=%d t1w=%d t1viol=%d"
          " balfail=%d ledviol=%d Gzero=%d s4twin=%d s4viol=%d s4proper=%d s4propera2=%d"
          % (maxn, tot["tw"], tot["c1"], tot["a2"], tot["shapeviol"], tot["one"],
             tot["one_with_X1X2_MinA"], tot["t1windows"], tot["t1viol"],
             tot["t1balance_fail"], tot["led_viol"], tot["G_zero"], tot["s4_twins"],
             tot["s4_viol"], tot["s4_proper"], tot["s4_proper_a2"]))
    for k in sorted(tot):
        if k.startswith("t1signs_"):
            print("   %s : %d" % (k, tot[k]))


if __name__ == "__main__":
    main()
