"""Central-element check (section F of the tower-lemma transcript)."""
import sys
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from collections import Counter

def central(rows):
    n = len(rows); R = tl.relset(rows)
    return [z for z in range(n) if all((z, y) in R or (y, z) in R for y in range(n) if y != z)]

def induced(rows, keep):
    R = tl.relset(rows); idx = {x: i for i, x in enumerate(keep)}
    out = [0] * len(keep)
    for a in keep:
        for b in keep:
            if (a, b) in R:
                out[idx[b]] |= 1 << idx[a]
    return tuple(out)

def run():
    tot = bad = 0; tycnt = Counter(); zface = Counter()
    seq = [(n, rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", True) for n in range(3, 10)]
    seq += [(10, r"C:\Users\user\shop4\data\tower-lemma-1206\core9-witness.bin", False),
            (11, r"C:\Users\user\shop4\data\tower-lemma-1206\core10-witness.bin", False),
            (13, r"C:\Users\user\shop4\data\fence-1206\wit87.bin", False)]
    for n, path, exhaustive in seq:
        P = tl.read_bin(path, n)
        for p in P:
            if exhaustive and not tl.classify(p)["tight"]:
                continue
            tot += 1
            Z = set(central(p)); keep = [x for x in range(n) if x not in Z]
            q = induced(p, keep)
            tow, ty = tl.is_tower(q) if keep else (True, [])
            tycnt[(n, tuple(sorted(ty)) if ty else ())] += 1
            zface[(n, len(Z), n - 3 * sum(1 for t in ty if t == 3))] += 1
            if not tow or any(t != 3 for t in ty):
                bad += 1
    print(f"tight posets examined (n<=9 exhaustive; n=10,11,13 witness bins): {tot}")
    print(f"central set Z = elements comparable to all others")
    print(f"mismatch |Z| != n - 3*(#V3 blocks): {sum(v for k, v in zface.items() if k[1] != k[2])}")
    print(f"residual (Q minus Z) not V3^k: {bad}")
    print("residual block multisets by n:")
    for k in sorted(tycnt):
        print("  ", k, tycnt[k])

run()
