"""Desk 10 -- THE LE-COUNT-VECTOR CERTIFIER (hand-off TOWER-R2FINAL-20261206 §8.3).

Certifier input: poset P (rows encoding, bit j of rows[i] <=> j < i) + window ideal D.
Everything below is EXACT integer arithmetic from the LE-count vector
        LES(S) := LEs(P \ S)   for S a bitmask, |S| <= 3,
plus exact pair counts of Q = P + z below C = P\D.

Certifier output (for one window):
  * full exit data (e,A,B,c,u,v,mu)
  * for every incomparable pair (x,y) of Q: N_Q(x,y), band status  -> killer list
  * for every exit pair (d,c), d in D, c in C, d perp c:
        L(d,c)   = LEs(P\{d,c})                     (prefix-legidity target)
        N_P(c<d) = #extensions of P with c before d (exact)
        PL(d,c)  = N_P(c<d) >= L(d,c)               (prefix-legidity on this pair)
        PEEL(d,c)= max_{x in Min(↓c)} [ LEs(P\{x,c}) - LEs(P\{x,c,d})
                                         - LEs(P\{x,c}\↑c) ]     (descent bound, Lemma D1)
        DEF(d,c) = defect of Thm 1.3 (extensions of P\c with zero legal gap before d)
        GAP(d,c) = gap-sum value of Thm 1.1 (== N_P(c<d), self-check)
  * verdict: PL-free killer exists?  descent-justified killer exists?

Lemmas the rig certifies (see memo TOWER-R2CERT-20261206):
  D1 (peel/descent bound)   N_P(c<d) >= PEEL(d,c)  and  PEEL(d,c) >= L(d,c)
                            for c in C of a star-sieved anti2 window  =>  PL always holds
                            on the exit pairs that matter.
  D2 (gap-sum, desk 9 Thm 1.1)  GAP(d,c) == N_P(c<d).
Usage: python w10_cert.py            (self-test on the desk-9 named faces)
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import in_band, is_chain
from w9_anti2 import sub, pop, gapsum_defect

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"

_cle = {}


def les(rows, mask):
    """LEs of the induced subposet on `mask` (memoized by (rows,mask))."""
    key = (rows, mask)
    v = _cle.get(key)
    if v is None:
        v = prep(sub(rows, mask))["eP"]
        _cle[key] = v
    return v


def rel_set(rows):
    rel = set()
    for i in range(len(rows)):
        r = rows[i]
        while r:
            b = r & -r
            rel.add((b.bit_length() - 1, i))
            r ^= b
    return rel


def peel_bound(rows, up, d, cc):
    """Lemma D1 bound:  max over x in Min(↓c) of
        LEs(P\{x,c}) - LEs(P\{x,c,d}) - LEs(P\{x,c} \ ↑c).
       Min(↓c) = minimal elements of the down-set of c (inside P\{c})."""
    n = len(rows)
    full = (1 << n) - 1
    dn = rows[cc]                      # down-set of c (closed)
    if dn == 0:
        return None                    # prefix-legidity case (Thm 1.2)
    us = up[cc]
    mins = [x for x in range(n) if dn >> x & 1 and (rows[x] & dn) == 0]
    best = None
    for x in mins:
        base = full & ~((1 << cc) | (1 << x))
        t = les(rows, base)
        t -= les(rows, base & ~(1 << d))
        t -= les(rows, base & ~us)
        if best is None or t > best:
            best = t
    return best


def exit_pair_data(rows, up, d, cc, PN):
    """Exact exit data for one (d,c) exit pair."""
    n = len(rows)
    full = (1 << n) - 1
    L = les(rows, full & ~((1 << d) | (1 << cc)))
    LeC = les(rows, (full ^ (0)) & ~((1 << cc))) - 0
    # LeC = LEs(C \ c) computed by caller (needs C); default None
    Ncd = PN[cc][d]
    return dict(L=L, N=Ncd, PL=(Ncd >= L), peel=peel_bound(rows, up, d, cc))


def certify(rows, D, want_defect=False):
    """Full certifier for the window (P, D).  Returns dict."""
    n = len(rows)
    s = prep(rows)
    full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
    up = F.closure_up(rows)
    C = full ^ D
    el = [i for i in range(n) if D >> i & 1]
    M = mu[D]
    star = all(not in_band(mu[D & ~upc[r]], M) for r in el)
    _, PN, _, _ = F.pair_counts_fast(rows)
    Q = W.insert_below(rows, C)
    Qt, QN, _, _ = F.pair_counts_fast(Q)
    naive, interior, _, _ = F.fast_has_interior(Q, want_pairs=True)
    rel = rel_set(Q)
    out = dict(n=n, rows=list(rows), D=bin(D), k=len(el), C=bin(C), mu=M,
               e=eP, star=star, naive=naive, band=[], pairs=[])
    if len(el) == 2:
        a, b = el
        chain2 = (up[a] >> b & 1) or (up[b] >> a & 1)
        out["chain2"] = chain2
        if not chain2 and C:
            nC = pop(C)
            c = (M - eP - (mu[1 << a] - eP) - (mu[1 << b] - eP)) // 2
            u = nC + 2 - pop(up[a])
            v = nC + 2 - pop(up[b])
            out.update(A=mu[1 << a] - eP, B=mu[1 << b] - eP, c=c, u=u, v=v)
    for x in range(len(Q)):
        for y in range(x + 1, len(Q)):
            if (x, y) in rel or (y, x) in rel:
                continue
            if in_band(QN[x][y], Qt):
                xd = "D" if x < n and D >> x & 1 else ("z" if x == n else "C")
                yd = "D" if y < n and D >> y & 1 else ("z" if y == n else "C")
                out["band"].append(["".join(sorted([xd, yd])), x, y, QN[x][y], Qt])
    # exit pairs (d in D, c in C, d perp c)
    for d in el:
        for cc in range(n):
            if not (C >> cc & 1):
                continue
            if (up[d] >> cc & 1) or (up[cc] >> d & 1):
                continue
            rec = exit_pair_data(rows, up, d, cc, PN)
            rec.update(d=d, c=cc, cminP=(rows[cc] == 0),
                       Cmin=(rows[cc] & C == 0), Dpred=pop(rows[cc] & D))
            if want_defect:
                g, defc, cnt = gapsum_defect(rows, up, d, cc)
                rec["gapsum"] = g
                rec["defect"] = defc
                rec["nLE"] = cnt
            out["pairs"].append(rec)
    return out


# ---------------------------------------------------------------- self-test
if __name__ == "__main__":
    t0 = time.time()
    FACES = [
        (7, [112, 112, 112, 0, 0, 0, 48], 0b11000),
        (7, [112, 112, 112, 0, 0, 0, 48], 0b101000),
        (7, [48, 48, 48, 0, 0, 0, 55], 0b11000),
        (7, [0, 37, 33, 33, 0, 0, 33], 0b10001),
        (7, [0, 37, 33, 33, 0, 0, 33], 0b110000),
        (7, [0, 101, 97, 97, 0, 0, 33], 0b10001),
    ]
    print("== certifier self-test on the desk-9 R2.anti2-delta faces ==")
    for (n, rows, D) in FACES:
        o = certify(tuple(rows), D, want_defect=True)
        band = o["band"]
        nonmin = [p for p in o["pairs"] if not p["cminP"]]
        print("n=%d P=%s D=%s  mu=%d e=%s A=%s B=%s c=%s (u,v)=(%s,%s) star=%s naive=%s"
              % (o["n"], o["rows"], o["D"], o["mu"], o["e"], o.get("A"), o.get("B"),
                 o.get("c"), o.get("u"), o.get("v"), o["star"], o["naive"]))
        print("   band pairs:", json.dumps(band))
        for p in nonmin:
            print("   exit(d=%d,c=%d) cminP=%s Dpred=%d L=%d N=%d PL=%s peel=%s "
                  "defect=%s/%s gapsum=%s"
                  % (p["d"], p["c"], p["cminP"], p["Dpred"], p["L"], p["N"], p["PL"],
                     p["peel"], p.get("defect"), p.get("nLE"), p.get("gapsum")))
    print("elapsed %.1f s" % (time.time() - t0))
