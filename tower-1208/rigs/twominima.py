"""Build towers, enumerate 2-minima extensions Q = {a,b} u R (b < R, a < A up-set),
classify, and report which are naive-tight. Explores the 2-minima reduction."""
import sys, itertools
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl

def tower_rows(comp):
    """comp: tuple of 1/3 block sizes. Return rows, block element lists."""
    rows = []; blocks = []
    for sz in comp:
        base = len(rows)
        if sz == 1:
            rows.append(0)
            blocks.append([base])
        else:
            # V3: elements base (isolated), base+1 < base+2
            rows.append(0)          # isolated
            rows.append(0)          # bottom
            rows.append((1 << (base + 1)) | 0)  # top: below bottom (and all earlier blocks)
            blocks.append([base, base + 1, base + 2])
    # add cross-block relations: element of block i below every element of later blocks
    n = len(rows)
    for bi in range(len(blocks)):
        for bj in range(bi + 1, len(blocks)):
            for x in blocks[bi]:
                for y in blocks[bj]:
                    rows[y] |= (1 << x)
    return rows, blocks

def comps(m):
    if m == 0:
        yield ()
        return
    if m >= 1:
        for c in comps(m - 1): yield c + (1,)
    if m >= 3:
        for c in comps(m - 3): yield c + (3,)

def upsets(rows):
    """all up-sets A (as masks) of R, excluding empty and full."""
    n = len(rows); R = tl.relset(rows); full = (1 << n) - 1
    out = []
    for mask in range(1, full):
        A = [i for i in range(n) if mask >> i & 1]
        ok = all(all((b in A) for b in range(n) if (a, b) in R) for a in A)
        if ok: out.append(mask)
    return out

def build_Q(rowsR, maskA):
    """Q = {a = 0, b = 1} u R (shifted by 2); b < R; a < A."""
    m = len(rowsR); n = m + 2
    rows = [0] * n
    rows[1] = 0                      # b minimal
    for i in range(m):
        rows[2 + i] = (rowsR[i] << 2) | 0b10   # below b and its R-predecessors
    for i in range(m):
        if maskA >> i & 1:
            for j in range(m):
                if rowsR[j] >> i & 1:        # i < j in R
                    pass
            rows[2 + i] |= 0b01              # a < i
    # transitivity: a < i and i < j  => a < j  handled by adding a below every element above A
    for i in range(m):
        if maskA >> i & 1:
            for j in range(m):
                if (i, j) in {(p, q) for p in range(m) for q in range(m) if rowsR[q] >> p & 1}:
                    rows[2 + j] |= 0b01
    return rows

if __name__ == "__main__":
    print("m  comp          |A|  naive  tight  minfaces  note")
    hits = []
    for m in range(1, 9):
        for comp in comps(m):
            rowsR, blocks = tower_rows(comp)
            for mask in upsets(rowsR):
                Q = build_Q(rowsR, mask)
                c = tl.classify(Q)
                tow, ty = tl.is_tower(Q)
                mn, mx = tl.minmax(Q)
                if c["naive"]:
                    hits.append((comp, mask, c["tight"], tow, c["T"]))
                    print(f"{m:2d} {str(comp):14s} {bin(mask).count('1'):2d}   {c['naive']}   {c['tight']}   "
                          f"Min={len(mn)} tower={tow} T={c['T']} interior={len(c['interior'])}")
    print("hits:", len(hits))
