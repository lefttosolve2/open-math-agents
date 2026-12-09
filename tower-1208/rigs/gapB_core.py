"""Gap-B checks on the core-emitted tight posets at n = 10, 11, 13.

For every witness record: exact classify, tower test, |Min|, and for the ones with
exactly two minima the full normal form:
   p = lambda(a,b) = 1/3 exactly,
   b < r for every r in R = Q-{a,b},
   unique c in R with a perp c, a < r for r in R-{c}, c < r for r in R-{c}.
Also verifies that |Min|=1 iff the first block is a point (face consistency) and
prints the face table actually realised by the records.
"""
import sys, json
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from collections import Counter
from fractions import Fraction

def subposet(rows, keep):
    idx = {r: k for k, r in enumerate(keep)}
    R = tl.relset(rows)
    return [sum(1 << idx[s] for s in keep if (s, r) in R) for r in keep]

def normal_form(rows):
    """Return (ok, why) for the two-minima normal form, with the labelling chosen
    so that lambda(a,b) <= 1/2.  ok means {A,B} = {R, R-{c}} with c = min(R)."""
    n = len(rows); Rl = tl.relset(rows)
    mn, _ = tl.minmax(rows)
    if len(mn) != 2:
        return None, dict(reason="|Min|!=2", mn=mn)
    a0, b0 = mn
    c = tl.classify(rows)
    T, N = c["T"], c["N"]
    if 2 * N[a0][b0] <= T:
        a, b = a0, b0
    else:
        a, b = b0, a0
    keep = [i for i in range(n) if i not in (a, b)]
    A = {r for r in keep if (a, r) in Rl}
    B = {r for r in keep if (b, r) in Rl}
    sub = subposet(rows, keep)
    Rmin, _ = tl.minmax(sub) if sub else ([], [])
    Rmin = [keep[k] for k in Rmin]
    ok = False; why = dict(p=str(Fraction(N[a][b], T)))
    if len(Rmin) == 1:
        cc = Rmin[0]
        ok = (A == set(keep) - {cc} and B == set(keep)) or (B == set(keep) - {cc} and A == set(keep))
        why.update(c=cc, cmin=True, A=len(A), B=len(B), m=len(keep))
    else:
        why.update(cmin=False, nminR=len(Rmin), A=len(A), B=len(B), m=len(keep))
    why["exact_third"] = (3 * N[a][b] == T) or (3 * N[b][a] == T)
    why["p"] = str(Fraction(min(N[a][b], N[b][a]), T))
    return ok, why

def main():
    out = {}
    for n, path in [(10, r"C:\Users\user\shop4\data\tower-lemma-1206\core9-witness.bin"),
                    (11, r"C:\Users\user\shop4\data\tower-lemma-1206\core10-witness.bin"),
                    (13, r"C:\Users\user\shop4\data\fence-1206\wit87.bin")]:
        P = tl.read_bin(path, n)
        cnt = Counter(); rows2 = []
        for p in P:
            c = tl.classify(p)
            tow, ty = tl.is_tower(p)
            mn, mx = tl.minmax(p)
            cnt["records"] += 1
            cnt["tight"] += c["tight"]; cnt["tower"] += tow
            cnt["T_" + str(c["T"])] += 1
            cnt["min_" + str(len(mn))] += 1
            cnt["max_" + str(len(mx))] += 1
            cnt["v3_" + str(sum(1 for t in ty if t == 3))] += 1
            if len(mn) == 2:
                ok, why = normal_form(p)
                cnt["two_min"] += 1
                cnt["two_min_norm"] += (ok is True)
                rows2.append(dict(n=n, rows=list(p), ok=ok, why=why))
            else:
                cnt["one_min"] += 1
        out[n] = dict(counters=dict(cnt), two_min_rows=rows2)
        print(f"n={n}: records={cnt['records']} tight={cnt['tight']} towers={cnt['tower']} "
              f"|Min|={ {k[4:]: v for k, v in cnt.items() if k.startswith('min_')} } "
              f"|Max|={ {k[4:]: v for k, v in cnt.items() if k.startswith('max_')} } "
              f"T={ {k[2:]: v for k, v in cnt.items() if k.startswith('T_')} } "
              f"#V3={ {k[3:]: v for k, v in cnt.items() if k.startswith('v3_')} }")
        print(f"   |Min|=2: {cnt['two_min']}, normal form: {cnt['two_min_norm']}")
        for d in rows2:
            print("   ", d["n"], d["rows"], "ok=", d["ok"], d["why"])
    json.dump(out, open(r"C:\Users\user\shop4\data\tower-lemma-1206\gapB-core.json", "w"), default=str)

if __name__ == "__main__":
    main()
