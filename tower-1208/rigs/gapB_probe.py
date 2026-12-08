"""GAP B probe: structure of ALL |Min|=2 posets at n<=9.

Hypotheses tested (all printed with computed counts):
  C1  |Min(R)| >= 2  =>  lambda(a,b) (the smaller orientation) lies strictly
      inside (1/3,2/3)  [would settle sub-gap S2 outright]
  C2  |Min(R)| = 1, c in B\\A (a perp c, b<c): T = 3*e(R) + J with J>=0;
      J=0 is the normal form.  If J>0 check that some pair is interior and
      record which (a,r) pairs are interior and the value of 2*e/T.
  C3  |Min(R)| = 1, c in A cap B  => lambda(a,b) = 1/2 exactly
  C4  |Min(R)| = 1, c in A\\B     => lambda(a,b) > 1/3 in the oriented labelling
"""
import sys, json, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from collections import Counter
from fractions import Fraction

def subposet(rows, keep):
    idx = {r: k for k, r in enumerate(keep)}
    R = tl.relset(rows)
    return [sum(1 << idx[s] for s in keep if (s, r) in R) for r in keep]

def main(nmax=9):
    t0 = time.time()
    out = Counter()
    detail = dict(C1_fail=[], C2_which=Counter(), C2_rows=[], C3_fail=[], C4_fail=[])
    maxJ = []
    for n in range(3, nmax + 1):
        P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
        for p in P:
            mn, _ = tl.minmax(p)
            if len(mn) != 2:
                continue
            a0, b0 = mn
            Rset = [i for i in range(n) if i not in (a0, b0)]
            sub = subposet(p, Rset)
            eR = tl.pair_counts(sub)[0] if sub else 1
            c = tl.classify(p)
            T, N = c["T"], c["N"]
            # orient: a = minimum with smaller first-slot count
            if 2 * N[a0][b0] <= T:
                a, b = a0, b0
            else:
                a, b = b0, a0
            p_ab = Fraction(N[a][b], T)
            R = tl.relset(p)
            mnR0, _ = tl.minmax(sub)
            mnR = [Rset[k] for k in mnR0]
            A = [r for r in Rset if (a, r) in R]
            B = [r for r in Rset if (b, r) in R]
            Ma = [r for r in mnR if (b, r) not in R]
            Mb = [r for r in mnR if (a, r) not in R]
            if len(mnR) >= 2:
                out["C1_cases"] += 1
                if Fraction(1, 3) < p_ab < Fraction(2, 3):
                    out["C1_p_interior"] += 1
                else:
                    out["C1_p_not_interior"] += 1
                    if len(detail["C1_fail"]) < 12:
                        detail["C1_fail"].append(dict(n=n, rows=list(p), T=T, p=str(p_ab),
                                                      minR=len(mnR), Ma=len(Ma), Mb=len(Mb),
                                                      naive=c["naive"], interior=len(c["interior"])))
            else:
                cc = mnR[0]
                kind = ("AB" if cc in A and cc in B else
                        ("Bonly" if cc in B else "Aonly"))
                out["single_" + kind] += 1
                if kind == "AB":
                    if p_ab != Fraction(1, 2):
                        detail["C3_fail"].append(dict(n=n, rows=list(p), p=str(p_ab)))
                    out["C3_p_half"] += (p_ab == Fraction(1, 2))
                if kind == "Aonly":
                    if p_ab <= Fraction(1, 3):
                        detail["C4_fail"].append(dict(n=n, rows=list(p), p=str(p_ab)))
                    out["C4_p_gt_third"] += (p_ab > Fraction(1, 3))
                if kind == "Bonly":
                    J = T - 3 * eR
                    out["B_J0" if J == 0 else ("B_Jpos" if J > 0 else "B_Jneg")] += 1
                    maxJ.append((J, n))
                    if J > 0:
                        # which pairs are interior?
                        inter = c["interior"]
                        kinds = []
                        for (x, y, nxy, t) in inter:
                            if {x, y} == {a, b}:
                                kinds.append("ab")
                            elif a in (x, y):
                                r = y if x == a else x
                                kinds.append("a:pos%d" % 0)
                            elif b in (x, y):
                                kinds.append("b")
                            else:
                                kinds.append("RR")
                        detail["C2_which"][tuple(sorted(set(kinds)))] += 1
                        if len(detail["C2_rows"]) < 12:
                            detail["C2_rows"].append(dict(n=n, rows=list(p), T=T, eR=eR, J=J,
                                                          p=str(p_ab), two_e_over_T=str(Fraction(2 * eR, T)),
                                                          abc=("ab" if any({x,y}=={a,b} for x,y,_,_ in inter) else "noab"),
                                                          interior=len(inter)))
        print(f"n={n} done {time.time()-t0:.1f}s", flush=True)
    print("\n== counters ==")
    for k, v in sorted(out.items()):
        print(f"  {k}: {v}")
    print("\nC1 failures (|Min(R)|>=2, p not interior):", len(detail["C1_fail"]))
    for d in detail["C1_fail"]:
        print("   ", d)
    print("\nC2 interior-pair kinds when J>0:", dict(detail["C2_which"]))
    for d in detail["C2_rows"]:
        print("   ", d)
    print("\nC3 failures:", len(detail["C3_fail"]), " C4 failures:", len(detail["C4_fail"]))
    print("max J over single-B case:", max(maxJ) if maxJ else None)
    json.dump(dict(counters=dict(out), C1_fail=detail["C1_fail"], C2_rows=detail["C2_rows"],
                    C2_which={str(k): v for k, v in detail["C2_which"].items()},
                    C3_fail=detail["C3_fail"], C4_fail=detail["C4_fail"]),
              open(r"C:\Users\user\shop4\data\tower-lemma-1206\gapB-probe.json", "w"), default=str)
    print("time %.1fs" % (time.time() - t0))

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)
