r"""Desk 6b -- decode the order-12 core witnesses: |P| = 11 tight class of (W).

Input: w6b-core12-witness.bin (tight order-12 posets from
  desk13q_w.exe lvl11.bin 11 0 3000000 t ...)
For every tight Q (order 12) and every minimum z:
  P = Q - z, C = up_Q(z)\{z}, D = P\C.
  If P has an interior pair ((W) hypothesis at |P| = 11): verify the full
  Thm-4.1 package (D singleton; Q tower = V3 (+) R with z chain bottom; P =
  2-antichain (+) R; unique interior pair at 1/2; Gamma = e/2; mu = 3e/2;
  star 2/3; C a tower).
Also: total minima, washing minima, towers, violations.

Usage: python w6b_core12.py
"""
import sys, json
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl
from fractions import Fraction

BIN = r"C:\Users\user\shop4\data\tower-lemma-1206\w6b-core12-witness.bin"
N = 12


def sub(rows, z):
    n = len(rows)
    keep = [x for x in range(n) if x != z]
    idx = {x: k for k, x in enumerate(keep)}
    out = []
    for x in keep:
        r = 0
        for y in keep:
            if rows[x] >> y & 1:
                r |= 1 << idx[y]
        out.append(r)
    return tuple(out)


def main():
    Qs = W.read_bin(BIN, N)
    st = dict(witnesses=len(Qs), tight=0, naive=0, towers=0, minima=0,
              hyp=0, hyp_tower=0, bad=0, D1=0, Pint1=0, Pint_half=0,
              Gamma_half=0, mu_3_2=0, star_2_3=0, antichain_form=0, Ctower=0)
    rows_out = []
    for qi, Q in enumerate(Qs):
        c = tl.classify(Q)
        tw, types = tl.is_tower(Q)
        mn = tl.minmax(Q)[0]
        st["tight"] += int(c["tight"])
        st["naive"] += int(c["naive"])
        st["towers"] += int(tw)
        rec = dict(i=qi, T=c["T"], tight=c["tight"], tower=tw, types=types,
                   minima=mn, wash=[])
        for z in mn:
            st["minima"] += 1
            P = sub(Q, z)
            pn, pint, pT, pN = F.fast_has_interior(P, want_pairs=True)
            keep = [x for x in range(N) if x != z]
            idx = {x: k for k, x in enumerate(keep)}
            C = 0
            for x in keep:
                if Q[x] >> z & 1:
                    C |= 1 << idx[x]
            full = (1 << (N - 1)) - 1
            D = full ^ C
            # C = induced subposet on the up-set (in P-labels)
            cl = [idx[x] for x in keep if C >> idx[x] & 1]
            cidx = {x: k for k, x in enumerate(cl)}
            Crows = tuple(sum((Q[x] >> y & 1) << cidx[y] for y in cl) for x in cl)
            ctw, _ = tl.is_tower(Crows)
            w = dict(z=z, P_naive=pn,
                     Pint=[(u, v, "%d/%d" % (a, b)) for (u, v, a, b) in pint],
                     D=bin(D), Dsz=bin(D).count("1"), Ctower=ctw)
            rec["wash"].append(w)
            if not pint:
                continue
            st["hyp"] += 1
            st["hyp_tower"] += int(tw)
            if not tw:
                st["bad"] += 1
                print("W VIOLATION", qi, z)
                continue
            st["D1"] += int(w["Dsz"] == 1)
            st["Pint1"] += int(len(pint) == 1)
            st["Ctower"] += int(ctw)
            if len(pint) == 1:
                u, v, num, den = pint[0]
                st["Pint_half"] += int(2 * num == den)
            idl = W.ideals(P)
            ei = W.e_ideals(P, idl)
            ef = W.e_filters(P)
            eP = ei[full]
            M = sum(ei[J] * ef[full ^ J] for J in idl if J & ~D == 0)
            Gam = M - eP
            st["Gamma_half"] += int(2 * Gam == eP)
            st["mu_3_2"] += int(2 * M == 3 * eP)
            if w["Dsz"] == 1:
                st["star_2_3"] += int(3 * eP == 2 * M)
                if len(pint) == 1:
                    u, v, _, _ = pint[0]
                    ok = (P[u] == 0 and P[v] == 0)
                    rest = [y for y in range(N - 1) if y not in (u, v)]
                    ok = ok and all((P[y] >> u & 1) and (P[y] >> v & 1) for y in rest)
                    st["antichain_form"] += int(ok)
        rows_out.append(rec)
    print("STATS", json.dumps(st, sort_keys=True))
    print()
    for r in rows_out:
        if any(x["Pint"] for x in r["wash"]):
            print("Q%02d T=%d tower=%s types=%s wash=%s"
                  % (r["i"], r["T"], r["tower"], r["types"],
                     [(x["z"], x["Dsz"], x["Pint"]) for x in r["wash"] if x["Pint"]]))
    json.dump(rows_out, open(r"C:\Users\user\shop4\data\tower-lemma-1206\w6b-core12.json", "w"))


if __name__ == "__main__":
    main()
