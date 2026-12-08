"""B-I on the core witness layers: every tight poset at n = 10, 11, 13.

For each core-emitted record (these are ALL tight posets at those orders, per the
oracle gates accepted = A000112(10) / A000112(11) and the n=13 census):
  - exact classify (T, naive, fair, interior),
  - if |Min(Q)| = 2: R = Q-{a,b}, check R naive-tight, |Min(R)|, and the normal form.

This is the B-I implication at n = 10, 11, 13 for the tight population; the only
naive-tight poset that is not tight is the pure chain (no incomparable pair, so B-I
is vacuous on it), which is why the tight witness layer covers the whole
naive-tight population at those orders up to that one chain.
"""
import sys, json
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from collections import Counter
from fractions import Fraction

BASE = r"C:\Users\user\shop4\data\tower-lemma-1206"
WIT = [(10, BASE + r"\core9-witness.bin"),
       (11, BASE + r"\core10-witness.bin"),
       (13, r"C:\Users\user\shop4\data\fence-1206\wit87.bin")]

def subposet(rows, keep):
    idx = {r: k for k, r in enumerate(keep)}
    Rel = tl.relset(rows)
    return [sum(1 << idx[s] for s in keep if (s, r) in Rel) for r in keep]

def main():
    out = {}
    for n, path in WIT:
        P = tl.read_bin(path, n)
        cnt = Counter(); rows2 = []
        for p in P:
            c = tl.classify(p)
            mn, _ = tl.minmax(p)
            cnt["records"] += 1
            cnt["tight"] += c["tight"]
            cnt["naive"] += c["naive"]
            cnt["T_" + str(c["T"])] += 1
            cnt["min_" + str(len(mn))] += 1
            if len(mn) == 2:
                a, b = mn
                keep = [i for i in range(n) if i != a and i != b]
                Rrows = subposet(p, keep)
                cR = tl.classify(Rrows)
                rmn, _ = tl.minmax(Rrows)
                cnt["two_min"] += 1
                cnt["R_naive"] += cR["naive"]
                cnt["R_min_" + str(len(rmn))] += 1
                if cR["interior"]:
                    cnt["B_I_VIOLATION"] += 1
                    print("VIOLATION", n, tuple(p))
                if c["interior"]:
                    cnt["Q_interior"] += 1
                rows2.append(dict(n=n, rows=list(p), T=c["T"], TR=cR["T"],
                                  R_naive=cR["naive"], R_min=len(rmn),
                                  p=str(Fraction(min(c["N"][a][b], c["N"][b][a]), c["T"])),
                                  naiveQ=c["naive"], intQ=len(c["interior"])))
        out[n] = dict(counters=dict(cnt), two_min=rows2)
        print(f"n={n}: {dict(cnt)}", flush=True)
        for d in rows2:
            print("   ", d)
    json.dump(out, open(BASE + r"\bi-core.json", "w"), default=str)
    tot = sum(v["counters"]["two_min"] for v in out.values())
    viol = sum(v["counters"].get("B_I_VIOLATION", 0) for v in out.values())
    print(f"\nTOTAL two-minima witness records {tot}, B-I violations {viol}")

if __name__ == "__main__":
    main()
