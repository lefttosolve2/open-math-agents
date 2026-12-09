"""Desk 6 -- the |P| = 10 layer of the forward classification (core witness file).

Input: w5-core11-witness.bin -- the 40 tight posets of order 11 emitted by
  desk13q_w.exe lvl10.bin 10 0 3000000 t
(parents = all 2 567 284 posets of order 10 = A000112(10); accepted = 46 749 427
children = A000112(11), so the enumeration is complete; tight = 40 = A000930(11)-1).

For every tight Q (order 11) and every minimum z:
  P = Q - z, C = up_Q(z)\\{z}, D = P\\C.
  If P has an interior pair ((W) hypothesis at |P| = 10), verify:
    |D| = 1, D = {x}, Q is a tower with Q = V3 (+) R, z the chain bottom,
    P = (2-antichain) (+) R, P has EXACTLY ONE interior pair, at value 1/2,
    Gamma = e(P)/2, mu(D) = 3e(P)/2, lambda_Q(z,x) = 2/3.

Usage: python w6_core.py
"""
import sys, json
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl
from fractions import Fraction

BIN = r"C:\Users\user\shop4\data\tower-lemma-1206\w5-core11-witness.bin"
N = 11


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
              Gamma_half=0, mu_3_2=0, star_2_3=0, antichain_form=0)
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
            # C = up_Q(z) \ {z}, in P-labels
            keep = [x for x in range(N) if x != z]
            idx = {x: k for k, x in enumerate(keep)}
            C = 0
            for x in keep:
                if Q[x] >> z & 1:      # z < x
                    C |= 1 << idx[x]
            full = (1 << (N - 1)) - 1
            D = full ^ C
            w = dict(z=z, P_naive=pn, Pint=[(u, v, "%d/%d" % (a, b)) for (u, v, a, b) in pint],
                     D=bin(D), Dsz=bin(D).count("1"))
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
            if len(pint) == 1:
                u, v, num, den = pint[0]
                st["Pint_half"] += int(2 * num == den)
            # Gamma = mu(D) - e(P): recompute mu by zeta
            idl = W.ideals(P)
            ei = W.e_ideals(P, idl)
            ef = W.e_filters(P)
            eP = ei[full]
            M = sum(ei[J] * ef[full ^ J] for J in idl if J & ~D == 0)
            Gam = M - eP
            st["Gamma_half"] += int(2 * Gam == eP)
            st["mu_3_2"] += int(2 * M == 3 * eP)
            # star value lambda_Q(z,x), x the single element of D
            if w["Dsz"] == 1:
                x = D.bit_length() - 1
                # lambda_Q(z,x) = e(P)/mu
                st["star_2_3"] += int(3 * eP == 2 * M)
                # P = 2-antichain (+) R ?  check: the two elements of the
                # interior pair are the two minima of P, both below all others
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
    json.dump(rows_out, open(r"C:\Users\user\shop4\data\tower-lemma-1206\w6-core11.json", "w"))


if __name__ == "__main__":
    main()
