"""Desk Q -- structural faces: A/B/B' regions, minima walks inside A=Wa&Wb, chain sets."""
import sys, os, json
from collections import Counter
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
import w29_census as W


def minof(Crows, mask):
    return [i for i in range(len(Crows)) if mask >> i & 1 and (Crows[i] & mask) == 0]


def ideals_of_size(Crows, mask, k):
    out = []

    def rec(cur, rest, depth):
        if depth == k:
            out.append(cur)
            return
        for y in minof(Crows, rest):
            rec(cur | (1 << y), rest ^ (1 << y), depth + 1)
    rec(0, mask, 0)
    return out


def chainsig(Crows, Wl, bound):
    """all minima walks of length <= bound with determined signature"""
    nC = len(Crows)
    out = []

    def rec(pref, rest, sig):
        if all(s is not None for s in sig):
            out.append((tuple(pref), tuple(sig)))
            return
        if len(pref) == bound:
            return
        for y in minof(Crows, rest):
            ns = list(sig)
            for k in range(3):
                if ns[k] is None and not (Wl[k] >> y & 1):
                    ns[k] = len(pref)
            rec(pref + [y], rest ^ (1 << y), ns)
    rec([], (1 << nC) - 1, [None, None, None])
    return out


def A3(R):
    print("A3 six-shape anatomy (xyx + yzz windows)")
    for r in R:
        c = W.cls_of(r["Us"])
        if c not in ("xyx", "yzz"):
            continue
        Wa, Wb, Wc = r["W"]
        A = Wa & Wb
        B = Wa & ~Wb
        Bp = Wb & ~Wa
        OUT = r["full"] & ~(Wa | Wb)
        mc = minof(r["Crows"], r["full"])
        print("")
        print("  --- C=%d cls=%s |Min(C)|=%d n=%d e=%d c=%d"
              % (r["C"], c, len(mc), r["n"], r["e"], r["cc"]))
        print("      Min(C)=%s  |A|=%d |B|=%d |B'|=%d |OUT|=%d  |C|=%d"
              % (mc, bin(A).count("1"), bin(B).count("1"), bin(Bp).count("1"),
                 bin(OUT).count("1"), r["nC"]))
        print("      Min(C)&A=%s Min(C)&B=%s Min(C)&B'=%s Min(C)&OUT=%s"
              % (minof(r["Crows"], r["full"] & A), minof(r["Crows"], r["full"] & B),
                 minof(r["Crows"], r["full"] & Bp), minof(r["Crows"], r["full"] & OUT)))
        print("      ideals inside A: size1=%d size2=%d"
              % (len(ideals_of_size(r["Crows"], A, 1)),
                 len(ideals_of_size(r["Crows"], A, 2))))
        for m in mc:
            rm = r["full"] ^ (1 << m)
            print("         Min(C\\%d)=%s &A=%s &B=%s &B'=%s &OUT=%s"
                  % (m, minof(r["Crows"], rm), minof(r["Crows"], rm & A),
                     minof(r["Crows"], rm & B), minof(r["Crows"], rm & Bp),
                     minof(r["Crows"], rm & OUT)))
        M = Counter(r["fp"])
        print("      support=%s" % sorted(M.items()))
        for t in sorted(M):
            print("         M%-10s=%-3d dk=%-4d G=%-4d DELTA=%-4d"
                  % (str(t), M[t], W.dk(*t), W.G(*t), W.DELTA(*t)))


def A4(R):
    print("A4 CUT FORMULA chain recomputation + atom identity")
    tot = 0
    bad = 0
    for r in R:
        rmax = W.maxexit(r["fp"])
        M = Counter(r["fp"])
        acc = Counter()
        for ch, sig in chainsig(r["Crows"], r["W"], rmax + 1):
            if sig in M:
                mask = r["full"]
                for y in ch:
                    mask ^= 1 << y
                acc[sig] += r["eC"][mask]
        ok = all(acc[t] == M[t] for t in M)
        tot += 1
        if not ok:
            bad += 1
            if bad <= 5:
                print("   MISMATCH C=%d: %s vs %s" % (r["C"], dict(acc), dict(M)))
    print("   chain recomputation: %d/%d windows exact" % (tot - bad, tot))
    print("   --- the six: atom identity 2e(C\\{m,u}) = 3e(C\\{m,v})")
    for r in R:
        c = W.cls_of(r["Us"])
        if c not in ("xyx", "yzz"):
            continue
        Wa, Wb, Wc = r["W"]
        A = Wa & Wb
        B = Wa & ~Wb
        Bp = Wb & ~Wa
        mc = minof(r["Crows"], r["full"])
        ma = minof(r["Crows"], r["full"] & A)
        m = ma[0] if len(ma) == 1 else None
        rm = r["full"] ^ (1 << m) if m is not None else r["full"]
        u = minof(r["Crows"], rm & Bp)
        v = minof(r["Crows"], rm & B)
        M = Counter(r["fp"])
        key1, key2 = ((1, 2, 1), (2, 1, 2)) if c == "xyx" else ((1, 2, 2), (2, 1, 1))
        s1 = M[key1]
        s2 = M[key2]
        e1 = r["eC"][rm ^ (1 << u[0])] if len(u) == 1 else None
        e2 = r["eC"][rm ^ (1 << v[0])] if len(v) == 1 else None
        lhs = 2 * e1 if e1 is not None else None
        rhs = 3 * e2 if e2 is not None else None
        print("   C=%-5d %s m=%s u=%s v=%s | M%s=%d e(C\\{m,u})=%s | M%s=%d e(C\\{m,v})=%s | 2*%s vs 3*%s -> %s"
              % (r["C"], c, m, u, v, key1, s1, e1, key2, s2, e2, e1, e2,
                 ("EQUAL" if lhs == rhs else "DIFFER")))
        if e1 is not None and s1 != e1:
            print("        FACE: M%s != e(C\\{m,u})" % (key1,))
        if e2 is not None and s2 != e2:
            print("        FACE: M%s != e(C\\{m,v})" % (key2,))
        if e1 is not None:
            R1 = rm ^ (1 << u[0])
            print("        Min(C\\{m,u})=%s  &W_b=%s (empty => walk gives e(C\\{m,u}))"
                  % (minof(r["Crows"], R1), minof(r["Crows"], R1 & Wb)))
        if e2 is not None:
            R2 = rm ^ (1 << v[0])
            print("        Min(C\\{m,v})=%s  &W_a=%s (empty => walk gives e(C\\{m,v}))"
                  % (minof(r["Crows"], R2), minof(r["Crows"], R2 & Wa)))


def A5(R):
    print("A5 the class 'C1 + |Min(C)|=2 + max exit<=2': shape census")
    cls = [r for r in R if len(minof(r["Crows"], r["full"])) == 2 and W.maxexit(r["fp"]) <= 2]
    print("   class size %d   by class: %s"
          % (len(cls), dict(Counter(W.cls_of(r["Us"]) for r in cls))))
    st = Counter()
    for r in cls:
        Wa, Wb, Wc = r["W"]
        A = Wa & Wb
        m_in = len(minof(r["Crows"], r["full"] & A))
        two = len(ideals_of_size(r["Crows"], A, 2))
        st[(W.cls_of(r["Us"]), m_in, two > 0)] += 1
    print("   (class, |Min(C)&A|, has 2-ideal in A): count")
    for k in sorted(st):
        print("      %-3s |Min(C)&A|=%-2d two-ideal=%-5s : %d" % (k[0], k[1], k[2], st[k]))
    n2 = sum(1 for r in cls if ideals_of_size(r["Crows"], (r["W"][0] & r["W"][1]), 2))
    print("   windows with a 2-element ideal inside A: %d / %d" % (n2, len(cls)))
    k2 = [r for r in cls if any(min(t[0], t[1]) >= 2 for t in r["fp"])]
    print("   class members realizing min(alpha,beta)>=2 : %d" % len(k2))
    for r in k2:
        print("      C=%d cls=%s support=%s" % (r["C"], W.cls_of(r["Us"]), sorted(set(r["fp"]))))
    print("   --- R-EXIT-DELTA global check")
    viol = []
    for r in R:
        M = Counter(r["fp"])
        un = {t: v for t, v in M.items()
              if W.DELTA(*t) and M.get((t[1], t[0], t[2]), 0) != v}
        if un and sum(W.DELTA(*t) * v for t, v in un.items()) != 0:
            viol.append((r["C"], W.cls_of(r["Us"]), un))
    print("   windows with an unpaired DELTA carrier of nonzero net mass: %d %s"
          % (len(viol), viol[:5]))
    anyc = []
    for r in R:
        M = Counter(r["fp"])
        if any(W.DELTA(*t) for t in M):
            anyc.append((r["C"], W.cls_of(r["Us"]),
                         {t: v for t, v in M.items() if W.DELTA(*t)}))
    print("   windows with ANY DELTA carrier: %d -> %s" % (len(anyc), anyc[:6]))


def main():
    face = sys.argv[1] if len(sys.argv) > 1 else "all"
    R = W.recs()
    print("windows %d" % len(R))
    if face in ("A3", "all"):
        A3(R)
    if face in ("A4", "all"):
        A4(R)
    if face in ("A5", "all"):
        A5(R)


if __name__ == "__main__":
    main()
