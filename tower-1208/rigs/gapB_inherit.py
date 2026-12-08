"""Test the 'interior-pair inheritance' implication for the two-minima reduction.

For every poset Q at n<=9 with |Min(Q)| = 2, let R = Q - {a,b}:
    R has an interior pair  =>  Q has an interior pair ?
Counts and counterexamples printed.
Also records, for naive Q, whether R is naive, and the R-tower type.
"""
import sys
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl

def subposet(rows, keep):
    idx = {r: k for k, r in enumerate(keep)}
    R = tl.relset(rows)
    return [sum(1 << idx[s] for s in keep if (s, r) in R) for r in keep]

def main(nmax=9):
    tot = 0; impl = 0; bad = []
    for n in range(3, nmax + 1):
        P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
        for p in P:
            mn, _ = tl.minmax(p)
            if len(mn) != 2:
                continue
            keep = [i for i in range(n) if i not in mn]
            sub = subposet(p, keep)
            cR = tl.classify(sub) if sub else dict(interior=[], naive=True)
            cQ = tl.classify(p)
            tot += 1
            if cR["interior"]:
                if cQ["interior"]:
                    impl += 1
                else:
                    if len(bad) < 10:
                        bad.append(dict(n=n, rows=list(p), TQ=cQ["T"], TR=cR["T"],
                                        Rinterior=len(cR["interior"])))
        print(f"n={n}: cumulative |Min|=2 posets {tot}, implications ok {impl}, counterexamples {len(bad)}", flush=True)
    print("\ncounterexamples:", bad)
    print("total", tot, "R-interior", impl + len(bad), "ok", impl)

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)
