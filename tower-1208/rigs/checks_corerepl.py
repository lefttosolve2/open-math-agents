"""Cross-check the independent classifier against the desk's line-for-line core replication."""
import sys, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
sys.path.insert(0, r"C:\Users\user\shop4\data\fence-1206")
import tl
from core_repl import core_tight

def run():
    t0 = time.time(); mism = []; tot = tight = 0
    for n in range(3, 9):
        P = tl.read_bin(rf"C:\Users\user\shop4\data\fence-1206\lvl{n}.bin", n)
        for p in P:
            mine = tl.classify(p)["tight"]
            theirs = bool(core_tight(p, n)[0])
            tot += 1
            if mine != theirs:
                mism.append((n, p, mine, theirs))
            if mine:
                tight += 1
        print("n", n, "compared", tot, f"{time.time()-t0:.1f}s", flush=True)
    print(f"total compared: {tot}; disagreements: {len(mism)}; tight: {tight}")

run()
