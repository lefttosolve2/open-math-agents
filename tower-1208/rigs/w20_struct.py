"""Desk EXCHANGE (20261207) -- structural checks that decide which sub-theorems are live.

FACES
  L1  partition lemma: D = Min(P)  =>  e = A_a+A_b+A_c      (all windows |P| <= NMAX)
  L2  C1 never occurs at |Min(P)| = 3: the sigma values there, max over the census
  L3  the C1 family's structural invariants (from the dump), incl. |Min(C)| vs twins
  L4  explicit re-verification of desk I F4c (pointwise induced swap) at the 4 n=8
      non-twin windows, printed in full
Usage: python w20_struct.py [NMAX]
"""
import sys, json
from fractions import Fraction
import w18_rgamma as R

TWO3 = Fraction(2, 3)


def face_L1(NMAX=8):
    print("L1  partition lemma: D = Min(P)  =>  e = A_a+A_b+A_c")
    tot = ok = bad = 0
    for n in range(4, NMAX + 1):
        for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in R.win_iter(n):
            if len([i for i in range(len(rows)) if rows[i] == 0]) != 3:
                continue
            tot += 1
            if eP == sum(A):
                ok += 1
            else:
                bad += 1
    print("   windows with |Min(P)| = 3: %d   identity holds %d   fails %d"
          % (tot, ok, bad))
    # and the arithmetic consequence under C1 is consistent (kappa = 4c)
    return tot, ok, bad


def face_L2(NMAX=8):
    print("L2  sigma at |Min(P)| = 3 windows: is 2/3 ever attained?")
    tot = 0
    best = Fraction(0)
    hist = {}
    for n in range(4, NMAX + 1):
        for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in R.win_iter(n):
            if len([i for i in range(len(rows)) if rows[i] == 0]) != 3:
                continue
            tot += 1
            sg = R.sigmas(eP, A, E, mu)
            for s in sg:
                hist[s] = hist.get(s, 0) + 1
                if s > best:
                    best = s
    print("   windows %d   max sigma %s   #(sigma = 2/3) %d"
          % (tot, best, hist.get(TWO3, 0)))
    top = sorted(hist.items(), key=lambda kv: -kv[1])[:6]
    print("   most frequent sigma:", [(str(a), b) for a, b in top])
    return tot, best


def face_L3(fn):
    recs = [json.loads(l) for l in open(fn)]
    print("L3  C1 family invariants (n = %d windows)" % len(recs))
    from collections import Counter
    print("   |Min(C)| x twin:", Counter((r["cmin"], r["twin"]) for r in recs))
    print("   |Min(P)| x twin:", Counter((r["minP"], r["twin"]) for r in recs))
    print("   C a chain x twin:", Counter((r["cchain"], r["twin"]) for r in recs))
    print("   nauto distribution:", Counter(r["nauto"] for r in recs))
    # multiset = constant triple?  (triple-twins)
    print("   triples all equal pointwise:", sum(1 for r in recs
          if all(t[0] == t[1] == t[2] for t in r["fp"])))
    # sizes of LE(C)
    print("   |LE(C)| distribution:", dict(sorted(Counter(len(r["fp"]) for r in recs).items())))
    # the twins with |Min(C)|=1: is the extra minimal element below none of D?
    return recs


def face_L4():
    print("L4  desk I F4c re-verification: the 4 non-twin C1 windows at n = 8")
    for (rows, C, D, x, A, E, cc, eP, mu, e, idl, up) in R.win_iter(8):
        sg = R.sigmas(eP, A, E, mu)
        if not all(s == TWO3 for s in sg):
            continue
        a, b, c3 = x
        Crows, kept = R.strip(rows, D)
        iC = {v: k for k, v in enumerate(kept)}
        Us = [R.remap(up[i] & C, iC) for i in x]
        if Us[0] == Us[1]:
            continue
        print("   rows=%s C=%d tri=%s U=%s" % (rows, C, x, Us))
        pi = None
        for q in __import__("itertools").permutations(kept):
            p = list(range(len(rows)))
            p[a] = b
            p[b] = a
            for t, v in enumerate(q):
                p[kept[t]] = v
            out = [0] * len(rows)
            for i in range(len(rows)):
                m = 0
                r = rows[i]
                while r:
                    bit = r & -r
                    j = bit.bit_length() - 1
                    r ^= bit
                    m |= 1 << p[j]
                out[p[i]] = m
            if tuple(out) == tuple(rows):
                pi = p
                break
        fp = R.firstpos(Crows, Us)
        badl = 0
        for L in R.le_list(Crows):
            Lm = tuple(iC[pi[kept[i]]] for i in L)
            t = []
            for U in Us:
                k = len(Crows)
                for i, v in enumerate(Lm):
                    if U >> v & 1:
                        k = i
                        break
                t.append(k)
            j = R.le_list(Crows).index(L)
            if tuple(t) != (fp[j][1], fp[j][0], fp[j][2]):
                badl += 1
                if badl < 3:
                    print("      FAIL L=%s fp=%s fp(piL)=%s" % (L, fp[j], tuple(t)))
        print("      pi=%s   LE(C)=%d   pointwise-swap failures %d"
              % (pi, len(fp), badl))


if __name__ == "__main__":
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    face_L1(NMAX)
    face_L2(NMAX)
    face_L3("w20-c1-dump-9.jsonl")
    face_L4()