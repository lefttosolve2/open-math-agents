"""Desk 10 -- W4: R2.chain FULL CERTIFIER (LE-count vector, proved injections).

Lemmas used (all n, proved in memo TOWER-R2CERT-20261206):
  (GE)   gap-enumeration identity (desk 9 Thm 4.1):
         N_Q(x_j,c) = sum_{r<j} N_{P\I_r}(x_j<c) + sum_{r>=j} inc_r
  (C1')  chain-prefix injection:  N_{P\I_r}(x_j<c) >= LEs(P\I_j\c)  for all r<=j-1
         (prepend x_{r+1}..x_j in front of any extension of P\I_j\c)
  (C2)   prefix-peel legidity:  for any y,x incomparable in R:
         N_R(y<x) >= LEs(down_R(y)) * LEs(R \ down_R(y) \ {x})
         (extensions of R\{y} whose first |down(y)| slots are exactly down(y):
          contribution >= 1 to the gap sum;  count = LE(down)*LE(rem))
  (C3)   c-first legidity (desk 9 Thm 1.2): N_R(c<x) >= LEs(R\{c,x}) for c minimal.
Certificate for the pair (x_j, c), computed from the LE-vector alone:
   LO = j * LEs(P\I_j\c) + sum_{r>=j} inc_r                     [via GE + C1']
   UP = mu - sum_{r<j} B_r ,  B_r = max( LEs((P\I_r)\c) if c minimal in P\I_r,
                                         LEs(down_{P\I_r}(c))*LEs((P\I_r)\down\{c}) )
        [via GE + C2/C3 on the complement counts]
   CERT  <=>  3*LO > mu  and  3*UP < 2*mu
Census over all star-sieved chain windows |P|<=N: band (census), cert (proved),
delta = band & !minC (desk-9 R2.chain-delta), cert-delta, noband (R2.chain-cc).
Usage: python w10_chain3.py [N] [cap10]
"""
import sys, json, time, os, struct
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
from w5_sweep3 import prep
from w7_shape import is_chain, in_band
from w9_anti2 import sub, pop
from w9_chain2 import chain_mseq
from w10_chain2 import le_all

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def certify(rows, D, chain, inc, mu, LEv, up, cands):
    n = len(rows)
    full = (1 << n) - 1
    k = len(chain)
    out = []
    for j, d in enumerate(chain):
        for c in cands(j, d):
            mask = full ^ sum(1 << y for y in chain[:j])
            LO = j * LEv[mask & ~(1 << c)] + sum(inc[r] for r in range(j, k + 1))
            Bsum = 0
            how = []
            JJ = 0
            for r in range(j):
                if r:
                    JJ |= 1 << chain[r - 1]
                mr = full ^ JJ
                b1 = 0
                if (rows[c] & mr) == 0:
                    b1 = LEv[mr & ~(1 << c)]
                dn = rows[c] & mr
                b2 = LEv[dn] * LEv[mr & ~dn & ~(1 << c)]
                B = max(b1, b2)
                Bsum += B
                how.append((b1 > 0, b2))
            UP = mu - Bsum
            out.append(dict(j=j, c=c, LO=LO, UP=UP, Bsum=Bsum))
    return out


def main(N=9, cap10=0):
    t0 = time.time()
    R = dict(starpass=0, lower=0, upper=0, naive=0,
             bandwin=0, bandwin_minC=0, certwin=0, certwin_minC=0,
             delta=0, delta_cert=0, delta_LO=0, delta_UP=0, delta_ccpair=0,
             delta_ccpair_twin=0, noband_twin=0, delta_cc_nontwin=0,
             cc_nontwin_faces=[],
             delta_hard=0, hard_faces=[], twinwin=0,
             noband=[], delta_faces=[], bandpairs=0, certpairs=0,
             per_level={}, minE1=10 ** 9, minE2=10 ** 9,
             LOfail=0, UPfail=0, delta_cc=0)
    for n in range(2, N + 1):
        path = W.LVL.format(n)
        if not os.path.exists(path):
            continue
        data = open(path, "rb").read()
        rec = 2 * n
        nrec = len(data) // rec
        if n >= 10 and cap10:
            nrec = min(nrec, cap10)
        lvl = dict(sp=0, band=0, minC=0, cert=0, delta=0, dcert=0)
        for off in range(0, nrec * rec, rec):
            rows = tuple(struct.unpack("<%dH" % n, data[off:off + rec]))
            s = prep(rows)
            full, idl, mu, upc, eP = s["full"], s["idl"], s["mu"], s["upc"], s["eP"]
            up = F.closure_up(rows)
            LEv = None
            for D in idl:
                if pop(D) < 3 or not is_chain(D, rows, up):
                    continue
                M = mu[D]
                sv = True
                for r in [i for i in range(n) if D >> i & 1]:
                    if in_band(mu[D & ~upc[r]], M):
                        sv = False
                        break
                if not sv:
                    continue
                R["starpass"] += 1
                lvl["sp"] += 1
                C = full ^ D
                if not C:
                    continue
                chain, mm = chain_mseq(rows, D, mu)
                k = len(chain)
                m = mm[0]
                R["lower" if m * 3 <= M else "upper"] += 1
                if LEv is None:
                    LEv, _ = le_all(rows)
                inc = []
                J = 0
                for t in range(k + 1):
                    if t:
                        J |= 1 << chain[t - 1]
                    inc.append(LEv[full ^ J])
                Q = W.insert_below(rows, C)
                Qt, QN, _, _ = F.pair_counts_fast(Q)
                naive, interior, _, _ = F.fast_has_interior(Q, want_pairs=True)
                if naive:
                    R["naive"] += 1
                    print("CHAIN-NAIVE", n, rows, bin(D), mm, flush=True)
                rel = []
                for i in range(len(Q)):
                    r = Q[i]
                    while r:
                        b = r & -r
                        rel.append((b.bit_length() - 1, i))
                        r ^= b
                rel = set(rel)
                bandlist = []
                for x in range(n):
                    if not (D >> x & 1):
                        continue
                    for y in range(n):
                        if not (C >> y & 1):
                            continue
                        if (x, y) in rel or (y, x) in rel:
                            continue
                        Ns = QN[x][y]
                        if 3 * Ns > M and 3 * Ns < 2 * M:
                            bandlist.append((chain.index(x), y, Ns,
                                             (rows[y] & C) == 0))
                certs = certify(rows, D, chain, inc, M, LEv, up,
                                lambda j, d: [y for (jj, y, Ns, mc) in bandlist
                                              if jj == j])
                cc = 0
                cctwin = 0
                for x in range(n):
                    if not (C >> x & 1):
                        continue
                    for y in range(x + 1, n):
                        if not (C >> y & 1):
                            continue
                        if (x, y) in rel or (y, x) in rel:
                            continue
                        if 3 * QN[x][y] > M and 3 * QN[x][y] < 2 * M:
                            cc += 1
                            if rows[x] == rows[y] and up[x] == up[y]:
                                cctwin += 1
                hasband = bool(bandlist)
                minC = any(b[3] for b in bandlist)
                if cctwin:
                    R["twinwin"] += 1
                certok = [t for t in certs if 3 * t["LO"] > M and 3 * t["UP"] < 2 * M]
                for t in certs:
                    if t["LO"] > 0:
                        pass
                # self-consistency: LO <= N <= UP for each certified pair
                for t in certs:
                    Ns = [b[2] for b in bandlist if b[0] == t["j"]
                          and b[1] == t["c"]]
                    if Ns:
                        Ns = Ns[0]
                        if t["LO"] > Ns:
                            R["LOfail"] += 1
                        if t["UP"] < Ns:
                            R["UPfail"] += 1
                for b in bandlist:
                    R["minE1"] = min(R["minE1"], 3 * b[2] - M)
                    R["minE2"] = min(R["minE2"], 2 * M - 3 * b[2])
                if hasband:
                    R["bandwin"] += 1
                    lvl["band"] += 1
                    R["bandpairs"] += len(bandlist)
                    if minC:
                        R["bandwin_minC"] += 1
                        lvl["minC"] += 1
                if certok:
                    R["certwin"] += 1
                    lvl["cert"] += 1
                    if any(b[3] for b in bandlist if (b[0], b[1]) in
                           [(t["j"], t["c"]) for t in certok]):
                        R["certwin_minC"] += 1
                if hasband and not minC:
                    R["delta"] += 1
                    lvl["delta"] += 1
                    if certok:
                        R["delta_cert"] += 1
                        lvl["dcert"] += 1
                    if cc > 0:
                        R["delta_ccpair"] += 1
                        if cctwin:
                            R["delta_ccpair_twin"] += 1
                        else:
                            R["delta_cc_nontwin"] += 1
                            if len(R["cc_nontwin_faces"]) < 30:
                                ccl = []
                                for x in range(n):
                                    if not (C >> x & 1):
                                        continue
                                    for y in range(x + 1, n):
                                        if not (C >> y & 1):
                                            continue
                                        if (x, y) in rel or (y, x) in rel:
                                            continue
                                        if 3 * QN[x][y] > M and \
                                                3 * QN[x][y] < 2 * M:
                                            ccl.append((x, y, QN[x][y], M,
                                                        rows[x] == rows[y],
                                                        up[x] == up[y]))
                                R["cc_nontwin_faces"].append(
                                    (n, list(rows), bin(D), mm, M,
                                     [(b[0], b[1], b[2]) for b in bandlist[:2]],
                                     ccl[:4]))
                    else:
                        R["delta_hard"] += 1
                        if len(R.get("hard_faces", [])) < 12:
                            R.setdefault("hard_faces", []).append(
                                (n, list(rows), bin(D), mm, M,
                                 [(b[0], b[1], b[2]) for b in bandlist[:3]]))
                    if any(3 * t["LO"] > M for t in certs):
                        R["delta_LO"] += 1
                    if any(3 * t["UP"] < 2 * M for t in certs):
                        R["delta_UP"] += 1
                    if len(R["delta_faces"]) < 30:
                        R["delta_faces"].append(
                            (n, list(rows), bin(D), mm, M,
                             [(b[0], b[1], b[2]) for b in bandlist[:3]],
                             [(t["j"], t["c"], t["LO"], t["UP"], t["Bsum"])
                              for t in certs[:3]], cc))
                    if not bandlist and cc == 0:
                        R["delta_cc"] += 1
                if not hasband and len(R["noband"]) < 12:
                    R["noband"].append((n, list(rows), bin(D), mm, M, cc,
                                        cctwin))
                    if cctwin:
                        R["noband_twin"] += 1
            R["per_level"][str(n)] = lvl
        print("level %d done: %s s %s" % (n, round(time.time() - t0, 1),
                                          json.dumps(lvl)), flush=True)
    print(json.dumps({k: v for k, v in R.items() if not isinstance(v, list)},
                     indent=1))
    print("noband (R2.chain-cc):")
    for x in R["noband"]:
        print("  ", json.dumps(x, default=str))
    print("hard_faces (delta, no CC pair):")
    for x in R["hard_faces"][:12]:
        print("  ", json.dumps(x, default=str))
    print("cc_nontwin_faces (delta, CC killers, no twin):")
    for x in R["cc_nontwin_faces"][:14]:
        print("  ", json.dumps(x, default=str))
    print("delta_faces:")
    for x in R["delta_faces"][:12]:
        print("  ", json.dumps(x, default=str))
    print("per_level:", json.dumps(R["per_level"]))
    print("elapsed %.1f s" % (time.time() - t0))
    json.dump(R, open(os.path.join(OUT, "w10-chain3-%d.json" % N), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9,
         int(sys.argv[2]) if len(sys.argv) > 2 else 0)
