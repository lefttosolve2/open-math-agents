"""GAP A probe: anatomy of the extreme minimum-triple.

For every poset with EXACTLY three minima whose three minimum-pairs are all
extreme (lambda <= 1/3 or >= 2/3), record
  * the labeled tournament pattern (Prop 4 says: always transitive),
  * the exact decomposition  E = 2S + X,  S = R_xy+R_xz+R_yz,
    X = sum over m, over elements s minimal in Q-m (s not a minimum of Q), of e(Q-{m,s})
    ("private mass above exactly one minimum"),
  * the exact identities  N(x<y) = T_x + N_{Q-z}(x<y)   and   T_x = sum of 2-deletions
  * which pairs of Q are interior and their type (minima-below pair).

Hypothesis-free: at n<=9 no naive-tight poset has 3 minima, so this probe looks
at the *witnesses* (locally extreme triples) and their interior pairs.
"""
import sys, json, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction
from collections import Counter, defaultdict

LVL = r"C:\Users\user\shop4\data\fence-1206\lvl{}.bin"


def subposet(rows, keep):
    n = len(keep)
    new = [0] * n
    for i, v in enumerate(keep):
        r = rows[v]
        m = 0
        for j, u in enumerate(keep):
            if r >> u & 1:
                m |= 1 << j
        new[i] = m
    return new


def mins_below(rows, mn):
    out = []
    for i in range(len(rows)):
        m = 0
        for k, x in enumerate(mn):
            if rows[i] >> x & 1:
                m |= 1 << k
        out.append(m)
    return out


def cnt(rows):
    if len(rows) == 0:
        return 1
    return tl.pair_counts(rows)[0]


def analyse(rows):
    n = len(rows)
    mn = [i for i in range(n) if rows[i] == 0]
    if len(mn) != 3:
        return None
    E, N = tl.pair_counts(rows)
    lam = {}
    pat = []
    for i in range(3):
        for j in range(i + 1, 3):
            v = Fraction(N[mn[i]][mn[j]], E)
            lam[(i, j)] = v
            if v <= Fraction(1, 3):
                pat.append((i, j))
            elif v >= Fraction(2, 3):
                pat.append((j, i))
            else:
                return None
    T = {}
    for m in range(3):
        T[m] = cnt(subposet(rows, [v for v in range(n) if v != mn[m]]))
    R = {}
    SUB1 = {}
    for i in range(3):
        keep1 = [v for v in range(n) if v != mn[i]]
        SUB1[i] = (keep1, subposet(rows, keep1))
    for i in range(3):
        for j in range(i + 1, 3):
            keep = [v for v in range(n) if v not in (mn[i], mn[j])]
            R[(i, j)] = cnt(subposet(rows, keep))
    S = sum(R.values())
    Xdec = E - 2 * S
    bad = []
    if sum(T.values()) != E:
        bad.append("sumT")
    for i in range(3):
        for j in range(i + 1, 3):
            k = 3 - i - j
            keep, sub = SUB1[k]
            pos = {v: t for t, v in enumerate(keep)}
            Ts, Ns = tl.pair_counts(sub)
            if N[mn[i]][mn[j]] != T[i] + Ns[pos[mn[i]]][pos[mn[j]]]:
                bad.append(("N", i, j))
    # T_i = R_ij + R_ik holds iff Q-m_i has exactly two minima
    two_min = {}
    for i in range(3):
        j, k = [t for t in range(3) if t != i]
        two_min[i] = (T[i] == R[(min(i, j), max(i, j))] + R[(min(i, k), max(i, k))])
    Xdirect = 0
    priv = defaultdict(list)
    for m in range(3):
        keep = [v for v in range(n) if v != mn[m]]
        sub = subposet(rows, keep)
        for t, v in enumerate(keep):
            if sub[t] == 0 and v not in mn:
                priv[m].append(v)
                Xdirect += cnt(subposet(rows, [u for u in range(n) if u not in (mn[m], v)]))
    mb = mins_below(rows, mn)
    above_one = Counter()
    for v in range(n):
        if v not in mn and bin(mb[v]).count("1") == 1:
            above_one[mb[v]] += 1
    c = tl.classify(rows)
    interior = [dict(u=u, v=v, type=(mb[u], mb[v]), lam=Fraction(nuv, TT))
                for (u, v, nuv, TT) in c["interior"]]
    return dict(n=n, mn=mn, pat=tuple(sorted(pat)), E=E, S=S, R={str(k): v for k, v in R.items()},
                T=[T[m] for m in range(3)], Xdec=Xdec, Xdirect=Xdirect, bad=bad, two_min=two_min,
                priv={str(k): list(v) for k, v in priv.items()},
                above_one={str(k): v for k, v in above_one.items()},
                ninterior=len(interior), interior=interior,
                lam={str(k): str(v) for k, v in lam.items()})


def run(nmax=8, show=4):
    tot = Counter(); Xc = Counter(); pat = Counter(); inttypes = Counter(); bad = 0
    examples = []
    for n in range(5, nmax + 1):
        P = tl.read_bin(LVL.format(n), n)
        k = 0
        for rows in P:
            a = analyse(rows)
            if a is None:
                continue
            k += 1
            tot[n] += 1
            Xc[(n, "X>0" if a["Xdec"] > 0 else "X=0")] += 1
            if a["Xdec"] != a["Xdirect"]:
                bad += 1
                print("X MISMATCH", n, rows, a["Xdec"], a["Xdirect"])
            if a["bad"]:
                print("IDENTITY FAIL", n, rows, a["bad"])
            pat[a["pat"]] += 1
            Xc[("twomin", tuple(int(a["two_min"][i]) for i in range(3)))] += 1
            for it in a["interior"]:
                inttypes[it["type"]] += 1
            if a["ninterior"] == 0:
                print("!!! NO INTERIOR", n, rows)
            if len(examples) < show * 20:
                examples.append((n, tuple(rows), a))
        print(f"n={n}: extreme 3-minima posets = {k}", flush=True)
    print("\nX>0 / X=0 by n:", dict(Xc), " mismatches:", bad)
    print("patterns:", dict(pat))
    print("interior-pair types (minima-below masks):", dict(inttypes))
    print("\n--- examples ---")
    for n, rows, a in examples[:show]:
        print(f"\nn={n} rows={rows}  mn={a['mn']}")
        print(f"  E={a['E']}  S={a['S']}  X={a['Xdec']}  T={a['T']}  lam={a['lam']}")
        print(f"  priv={a['priv']}  above_one={a['above_one']}  nint={a['ninterior']}")
        for it in a["interior"][:10]:
            print(f"    interior {it['u']},{it['v']} type={it['type']} lam={it['lam']}")


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
