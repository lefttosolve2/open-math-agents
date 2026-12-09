import sys, os, ast, itertools
sys.stdout.reconfigure(errors="replace")
from fractions import Fraction
# PARENT DOOR for desk N: recompute taxonomy + per-pair decomposition from the dump, U-pattern split.
import re
def parse(l):
    return ast.literal_eval(re.sub(r'\btrue\b','True',re.sub(r'\bfalse\b','False',l.strip())))
recs = [parse(l) for l in open("C:/Users/user/shop4/data/tower-lemma-1206/w20-c1-dump-10.jsonl")]
print("records", len(recs))

def Tval(a, b, g, P, Q):
    def Pm(u, v, gg):
        s = 0
        for i in range(P):
            for j in range(i+1, Q):
                if i <= u and j <= v:
                    s += (gg+1) + (1 if i <= gg else 0) + (1 if j <= gg else 0)
        return s
    d3 = Pm(a, b, g) - Pm(b, a, g)
    return d3 + (min(a, b)+1)*(b-a)

def Gval(a, b, g, P, Q):
    def Pm(u, v, gg):
        s = 0
        for i in range(P):
            for j in range(i+1, Q):
                if i <= u and j <= v:
                    s += (gg+1) + (1 if i <= gg else 0) + (1 if j <= gg else 0)
        return s
    d3 = Pm(a, b, g) - Pm(b, a, g)
    dk = (g+3)*(b-a) + min(b, g) - min(a, g)
    return d3 + (min(a, b)-g-2)*(b-a) + min(a, g) - min(b, g)

from collections import Counter
pat = Counter(); sumsG = Counter(); pairs3 = Counter(); nonzero_pair_windows = []
form = Counter()
for r in recs:
    Us = r["Us"]; fp = r["fp"]
    a_, b_, c_ = (1 if Us[0]==Us[1] else 0, 1 if Us[0]==Us[2] else 0, 1 if Us[1]==Us[2] else 0)
    key = ("ab" if a_ else "") + ("ac" if b_ else "") + ("bc" if c_ else "")
    pat["twin=" + (key if key else "xyz")] += 1
    # T multiset + G sum
    Pm_ = 4; Qm_ = 5   # box for d3 sums? NO: desk I formula uses positions in C of length |C|; use triple positions directly with P=|C|+1 upper bound? recompute exactly as memo: P(u,v,g)=sum over 0<=i<j with bounds from C-size. Use per-window C size:
    nC = len(r["fp"][0])  # 3
    Lmax = r.get("Lmax")
    # desk I Z3: positions in LE(C): alpha,beta,gamma in 0..|LE? positions are POS indices (0..|C|-1). |C| from Crows: use popcount(C mask)
    mC = bin(r["C"]).count("1")
    Ts = [Tval(t[0], t[1], t[2], mC, mC) for t in map(tuple, fp)]
    Gs = [Gval(t[0], t[1], t[2], mC, mC) for t in map(tuple, fp)]
    sT, sG = sum(Ts), sum(Gs)
    sumsG["sumG=0" if sG == 0 else "sumG=%d" % sG] += 1
    # per-pair decomposition: the D-pairs (a,b),(a,c),(b,c): window has 3 pairs; per-pair sum over LEs of d3 for that pair's triple orientation
    pairs = []
    for (i, j) in [(0, 1), (0, 2), (1, 2)]:
        s = sum(Tval(fp[k][i], fp[k][j], fp[k][3- i - j], mC, mC) for k in range(len(fp)))
        pairs.append(s)
    nz = [s for s in pairs if s != 0]
    if nz:
        nonzero_pair_windows.append((r["C"], tuple(r["tri"]), tuple(pairs)))
        pairs3[len(nz)] += 1
    c = Counter(Ts)
    if all(v == 0 for v in Ts):
        form["T==0"] += 1
    else:
        sym = sorted(set(abs(x) for x in Ts))
        ks = [x for x in Ts if x > 0]; ks2 = -sum(x for x in Ts if x < 0)
        form["sym|T|=%s ratio" % (sym,)] += 1
print("U-pattern split:", dict(pat))
print("sumG:", dict(sumsG))
print("windows with nonzero pairs:", len(nonzero_pair_windows), "by #nonzero pairs:", dict(pairs3))
print("forms:", dict(list(form.items())[:8]))
mags = sorted(set(abs(s) for w in nonzero_pair_windows for s in w[2] if s))
print("nonzero-pair magnitudes:", mags)
