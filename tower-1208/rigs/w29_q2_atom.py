"""Desk Q re-fire (20261208, row C5-19612) -- ATTACK 2: the atom identity faces.

GP841: every number printed by THIS rig.  Primitives read-only from w18_rgamma.py;
window builder + functionals (P/d3/dk/G/DELTA, cls_of, build, recs) reused READ-ONLY from
the dead desk Q survivors w29_census.py / w29_shape.py, plus this desk's w29_q1_twin.py
(shape_of, regions, swapinv, cutsums, minof via w29_shape).

ATOMS of a window: minima-walk chains p = (y_1..y_k) of the ideal lattice of C, k <= K,
value e(C\\p); the empty chain has value c = e(C).
CUT FORMULA (desk O, PROVED all n): each realized M(t) with max(t)+1 <= K is the 0/1 sum
   vec(t) = sum over chains p of length max(t)+1 whose exit-signature is t of atom(p).
C1 forms on the atom space (desk O 3 L7 convention; own code, exact Fractions):
   C1a(t)  = F(t) - 2[(alpha+1)+(beta+1)+(gamma+1)] - 12   ->  e - 2E - 12c = 0  at C1
   C1b(t)  = dk(t)                                         ->  kappa_a - kappa_b = 0 at C1
   C1c(t)  = dk_ac(t)                                      ->  kappa_a - kappa_c = 0 at C1
   walk_p  = atom(p) - sum_{y in Min(C\\p)} atom(p+y)       -> 0 for EVERY poset, every p
TARGETS (sharp ratio forms, twin-mirror aware):
   xyx: 2 vec(1,2,1) - 3 vec(2,1,2)     yzz: 3 vec(1,2,2) - 2 vec(2,1,1)
   xyz: sum over G-carrier swap pairs (vec(t) - vec(swap t))
   xxx/xxy: sum_t G(t) vec(t)   (G = 0 pointwise at twins)

FACES
  T0  certificate of the sharp ratio form at the six + the numeric identity it evaluates to
  T1  same over the class C1 + |Min(C)|=2 + maxexit<=2, with the non-certified roster
  T2  class counts by depth + named boundary (the maxexit>=3 windows)
  T3  atom<->mass bridge: the CUT-FORMULA chain sums reproduce e, A_a, A_b, A_c, E_ab, E_ac,
      E_bc, c, kappa_a-kappa_b, kappa_a-kappa_c from the dump masses -- all 1,907
  T4  coverage tally of the sumG certificate over all 1,907 + the coefficient roster
Usage: python w29_q2_atom.py [T0|T1|T2|T3|T4|all] [K]
"""
import sys, os, json, time
from collections import Counter
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
import w29_census as W
import w29_shape as WS
import w29_q1_twin as Q

K_DEFAULT = 3


# ------------------------------------------------------------------ per-triple forms
def F(alpha, beta, gamma):
    """shuffle count of {a,b,c} into gaps 0..alpha/beta/gamma (own code, desk I Z3 form)"""
    tot = 0
    for i in range(alpha + 1):
        for j in range(beta + 1):
            for k in range(gamma + 1):
                if i == j == k:
                    tot += 6
                elif i == j or i == k or j == k:
                    tot += 2
                else:
                    tot += 1
    return tot


def Aa(t):
    a, b, g = t
    return (b + 1) * (g + 1) + min(b, g) + 1


def Ab(t):
    a, b, g = t
    return (a + 1) * (g + 1) + min(a, g) + 1


def Ac(t):
    a, b, g = t
    return (a + 1) * (b + 1) + min(a, b) + 1


def Eab(t):
    return t[2] + 1


def Eac(t):
    return t[1] + 1


def Ebc(t):
    return t[0] + 1


def Fs(t):
    return F(*t)


def C1a(t):
    return F(*t) - 2 * (Eab(t) + Eac(t) + Ebc(t)) - 12


def dkac(t):
    """per-triple kappa_a - kappa_c: (gamma-alpha)(beta+3) + min(beta,gamma) - min(alpha,beta)
       (own derivation: (Aa - 2Ebc) - (Ac - 2Eab), summands from desk I Z3)"""
    a, b, g = t
    return (g - a) * (b + 3) + min(b, g) - min(a, b)


# ------------------------------------------------------------------ atom space
def atoms(r, K):
    ch = [()]
    frontier = [((), r["full"])]
    for _ in range(K):
        nxt = []
        for pref, mask in frontier:
            for y in WS.minof(r["Crows"], mask):
                nxt.append((pref + (y,), mask ^ (1 << y)))
        ch.extend(p for p, _ in nxt)
        frontier = nxt
    vals = []
    for p in ch:
        m = r["full"]
        for y in p:
            m ^= 1 << y
        vals.append(r["eC"][m])
    return ch, vals


def sig_of(r, pref):
    sig = []
    for k in range(3):
        t = r["nC"]
        for j, y in enumerate(pref, start=1):
            if not (r["W"][k] >> y & 1):
                t = j - 1
                break
        sig.append(t)
    return tuple(sig)


def space(r, K):
    ch, vals = atoms(r, K)
    idx = {c: i for i, c in enumerate(ch)}
    N = len(ch)
    M = Counter(r["fp"])
    vecs = {}
    for t in M:
        rl = max(t) + 1
        v = [Fraction(0)] * N
        if rl <= K:
            for c in ch:
                if len(c) == rl and sig_of(r, c) == t:
                    v[idx[c]] = 1
        vecs[t] = v
    def mk(f):
        v = [Fraction(0)] * N
        for t, v0 in vecs.items():
            cf = Fraction(f(t))
            if cf:
                v = [x + cf * y for x, y in zip(v, v0)]
        return v
    base = [mk(C1a), mk(lambda t: W.dk(*t)), mk(dkac)]
    walk = []
    for c in ch:
        if len(c) < K:
            v = [Fraction(0)] * N
            v[idx[c]] = Fraction(1)
            mask = r["full"]
            for y in c:
                mask ^= 1 << y
            for y in WS.minof(r["Crows"], mask):
                j = idx.get(c + (y,))
                if j is not None:
                    v[j] -= 1
            if any(v):
                walk.append(v)
    return ch, vals, idx, N, vecs, base, walk, M


def qsolve(basis, target):
    """exact Q-solve of sum_i c_i basis_i = target.
       rows = atoms, columns = forms + the target column (desk O `solve` shape).
       returns (coeffs, residual vector)"""
    n = len(basis)
    na = len(target)
    if n == 0:
        return [], list(target)
    Mx = [[basis[i][j] for i in range(n)] + [target[j]] for j in range(na)]
    piv = {}
    row = 0
    for col in range(n):
        p = None
        for i in range(row, na):
            if Mx[i][col] != 0:
                p = i
                break
        if p is None:
            continue
        Mx[row], Mx[p] = Mx[p], Mx[row]
        pv = Mx[row][col]
        Mx[row] = [x / pv for x in Mx[row]]
        for i in range(na):
            if i != row and Mx[i][col] != 0:
                f = Mx[i][col]
                Mx[i] = [x - f * y for x, y in zip(Mx[i], Mx[row])]
        piv[col] = row
        row += 1
        if row == na:
            break
    coeff = [Fraction(0)] * n
    for col, rr in piv.items():
        coeff[rr] = Mx[rr][n]
    acc = [Fraction(0)] * na
    for i in range(n):
        if coeff[i]:
            acc = [x + coeff[i] * y for x, y in zip(acc, basis[i])]
    return coeff, [t - x for t, x in zip(target, acc)]


def target_of(r, K):
    """(name, atom vector) of the sharp ratio form at this window"""
    cls = W.cls_of(r["Us"])
    ch, vals, idx, N, vecs, base, walk, M = space(r, K)
    v = [Fraction(0)] * N
    if cls == "xyx":
        nm = "2M(1,2,1)-3M(2,1,2)"
        if (1, 2, 1) in vecs:
            v = [x + 2 * y for x, y in zip(v, vecs[(1, 2, 1)])]
        if (2, 1, 2) in vecs:
            v = [x - 3 * y for x, y in zip(v, vecs[(2, 1, 2)])]
    elif cls == "yzz":
        nm = "3M(1,2,2)-2M(2,1,1)"
        v = [x + 3 * y for x, y in zip(v, vecs[(1, 2, 2)])]
        v = [x - 2 * y for x, y in zip(v, vecs[(2, 1, 1)])]
    elif cls == "xyz":
        pairs = [(t, (t[1], t[0], t[2])) for t in sorted(M)
                 if W.G(*t) and (t[1], t[0], t[2]) in M and (t[1], t[0], t[2]) > t]
        nm = "sum over %d swap-pairs" % len(pairs)
        for t, sw in pairs:
            v = [x + y for x, y in zip(v, vecs[t])]
            v = [x - y for x, y in zip(v, vecs[sw])]
    else:
        nm = "sumG-form (twins)"
        for t, cnt in M.items():
            if W.G(*t):
                v = [x + cnt * Fraction(W.G(*t)) * y for x, y in zip(v, vecs[t])]
    return nm, v, (ch, vals, idx, N, vecs, base, walk, M)


def masses_from_dump(r):
    e, A, E, c = r["e"], r["A"], r["E"], r["cc"]
    return dict(e=e, A=A, E=E, c=c,
                kab=(A[0] - 2 * E[2]) - (A[1] - 2 * E[1]),
                kac=(A[0] - 2 * E[2]) - (A[2] - 2 * E[0]),
                mass=e - 2 * (E[0] + E[1] + E[2]) - 12 * c)


def carrier_atoms(r):
    """(m,u,v) of desk O 2.4 plus the two carrier atoms, twin-mirror aware"""
    s = Q.shape_of(r)
    ma = WS.minof(r["Crows"], s["A"])
    m0 = ma[0] if len(ma) == 1 else None
    if m0 is None:
        return None
    rm = r["full"] ^ (1 << m0)
    u = WS.minof(r["Crows"], rm & s["Cp"])
    vv = WS.minof(r["Crows"], rm & s["B"])
    if len(u) != 1 or len(vv) != 1:
        return dict(m=m0, u=u, v=vv, e1=None, e2=None)
    return dict(m=m0, u=u, v=vv,
                e1=r["eC"][rm ^ (1 << u[0])], e2=r["eC"][rm ^ (1 << vv[0])])


# ------------------------------------------------------------------ faces
def T0(R, K):
    print("T0 the six: atom-space certificate of the sharp ratio form (K=%d)" % K)
    for r in R:
        cls = W.cls_of(r["Us"])
        if cls not in ("xyx", "yzz"):
            continue
        nm, v, sp = target_of(r, K)
        ch, vals, idx, N, vecs, base, walk, M = sp
        c3, res3 = qsolve(base, v)
        c4, res4 = qsolve(base + [[Fraction(1)] * N], v)
        c5, res5 = qsolve(base + walk, v)
        print("   C=%-5d %-4s %-22s coeff(C1a,C1b,C1c)=%-28s C1-only resid=0? %s"
              % (r["C"], cls, nm, str([str(x) for x in c3]), all(x == 0 for x in res3)))
        print("        +const resid=0? %s  +walks resid=0? %s  support=%s"
              % (all(x == 0 for x in res4), all(x == 0 for x in res5), sorted(M)))
        ca = carrier_atoms(r)
        m = masses_from_dump(r)
        if ca and ca["e1"] is not None:
            lhs = (2 * ca["e1"] - 3 * ca["e2"]) if cls == "xyx" else (3 * ca["e1"] - 2 * ca["e2"])
            cf = c3[1] if len(c3) > 1 else Fraction(0)
            rhs = cf * m["kab"]
            print("        m=%s u=%s v=%s e(C\\{m,u})=%s e(C\\{m,v})=%s | LHS(2e-3e mirror)=%s"
                  "  RHS=coeff*%s*(kappa_a-kappa_b)=%s -> %s"
                  % (ca["m"], ca["u"], ca["v"], ca["e1"], ca["e2"], lhs, cf, rhs,
                     "EQUAL" if lhs == rhs else "DIFFER"))
        else:
            print("        carrier-atom shape not the 2.4 singleton shape: %s" % (ca,))


def T1(R, K):
    print("T1 class C1 + |Min(C)|=2 + maxexit<=2: certificate tally (K=%d)" % K)
    cls2 = [r for r in R if len(WS.minof(r["Crows"], r["full"])) == 2
            and W.maxexit(r["fp"]) <= 2]
    print("   class size %d  by class %s" % (len(cls2), dict(Counter(W.cls_of(r["Us"]) for r in cls2))))
    tally = Counter()
    miss = []
    for r in cls2:
        nm, v, sp = target_of(r, K)
        ch, vals, idx, N, vecs, base, walk, M = sp
        c3, res3 = qsolve(base, v)
        c5, res5 = qsolve(base + walk, v)
        ok3 = all(x == 0 for x in res3)
        ok5 = all(x == 0 for x in res5)
        tally[(W.cls_of(r["Us"]), "C1-only" if ok3 else ("C1+walk" if ok5 else "NONE"))] += 1
        if not (ok3 or ok5):
            miss.append((r["depth"], W.cls_of(r["Us"]), r["C"], nm))
    print("   tally %s" % dict(sorted(tally.items())))
    print("   non-certified roster %s" % sorted(miss))


def T2(R, K):
    print("T2 qualifying class counts by depth + named boundary")
    for lab in ("8", "9", "10"):
        s = [r for r in R if r["depth"] == lab
             and len(WS.minof(r["Crows"], r["full"])) == 2 and W.maxexit(r["fp"]) <= 2]
        print("   depth %s: |class|=%d  %s" % (lab, len(s), dict(Counter(W.cls_of(r["Us"]) for r in s))))
    tot = [r for r in R if len(WS.minof(r["Crows"], r["full"])) == 2]
    print("   |Min(C)|=2 total %d ; by maxexit %s"
          % (len(tot), dict(sorted(Counter(W.maxexit(r["fp"]) for r in tot).items()))))
    print("   |Min(C)|=2, depth 10 only, by maxexit %s"
          % dict(sorted(Counter(W.maxexit(r["fp"]) for r in tot if r["depth"] == "10").items())))
    bd = sorted((r["depth"], W.cls_of(r["Us"]), r["C"], W.maxexit(r["fp"]),
                 len(WS.minof(r["Crows"], r["full"])), Q.swapinv(r))
                for r in R if W.maxexit(r["fp"]) >= 3)
    print("   named boundary maxexit>=3 (depth, cls, C, maxexit, |Min(C)|, swapinv): %s" % bd)


def T3(R, K):
    print("T3 atom<->mass bridge over all %d windows (M(t) from own CUT FORMULA chain sums)" % len(R))
    bad = Counter()
    n = 0
    for r in R:
        acc, chains, r_len = Q.cutsums(r, K)
        m = masses_from_dump(r)
        n += 1
        if any(acc.get(t, 0) != Counter(r["fp"]).get(t, 0) for t in set(acc) | set(r["fp"])):
            bad["cutsum-vs-fp"] += 1
        S = lambda f: sum(v * f(t) for t, v in acc.items())
        if S(Fs) != m["e"]:
            bad["F->e"] += 1
        if S(Aa) != m["A"][0] or S(Ab) != m["A"][1] or S(Ac) != m["A"][2]:
            bad["A_x"] += 1
        if S(Eab) != m["E"][0] or S(Eac) != m["E"][1] or S(Ebc) != m["E"][2]:
            bad["E_xy"] += 1
        if sum(acc.values()) != m["c"]:
            bad["c=|LE(C)|"] += 1
        if S(lambda t: W.dk(*t)) != m["kab"]:
            bad["dk->kab"] += 1
            if bad["dk->kab"] <= 3:
                print("      dk face C=%s cls=%s Sdk=%s kab=%s Sdkac=%s kac=%s"
                      % (r["C"], W.cls_of(r["Us"]), S(lambda t: W.dk(*t)), m["kab"],
                         S(dkac), m["kac"]))
        if S(dkac) != m["kac"]:
            bad["dkac->kac"] += 1
        if S(C1a) != m["mass"]:
            bad["C1a->mass"] += 1
    print("   windows %d   failure counter %s" % (n, dict(bad)))
    n2 = b2 = 0
    for r in R:
        if W.maxexit(r["fp"]) > K - 1:
            continue
        acc, chains, r_len = Q.cutsums(r, K)
        m = masses_from_dump(r)
        S = lambda f: sum(v * f(t) for t, v in acc.items())
        n2 += 1
        if (S(Fs) != m["e"] or S(Aa) != m["A"][0] or S(Ab) != m["A"][1] or S(Ac) != m["A"][2]
                or S(Eab) != m["E"][0] or S(Eac) != m["E"][1] or S(Ebc) != m["E"][2]
                or S(lambda t: W.dk(*t)) != m["kab"] or S(dkac) != m["kac"] or S(C1a) != m["mass"]):
            b2 += 1
    print("   bridge exact on %d/%d windows with maxexit <= %d (all atoms covered by K=%d)"
          % (n2 - b2, n2, K - 1, K))


def T4(R, K):
    print("T4 sumG certificate coverage over all %d (target sum_t G(t) vec(t))" % len(R))
    tally = Counter()
    miss = []
    coef = Counter()
    for r in R:
        nm, v, sp = target_of(r, K)
        ch, vals, idx, N, vecs, base, walk, M = sp
        c3, res3 = qsolve(base, v)
        c5, res5 = qsolve(base + walk, v)
        if all(x == 0 for x in res3):
            tally["certified C1-only"] += 1
            coef[(W.cls_of(r["Us"]), tuple(str(x) for x in c3))] += 1
        elif all(x == 0 for x in res5):
            tally["certified C1+walk"] += 1
            coef[(W.cls_of(r["Us"]), tuple(str(x) for x in c5[:3]))] += 1
        else:
            tally["NOT certified"] += 1
            miss.append((r["depth"], W.cls_of(r["Us"]), r["C"], W.maxexit(r["fp"])))
    print("   %s" % dict(tally))
    print("   coefficient roster %s" % dict(sorted(coef.items())))
    print("   non-certified roster %s" % sorted(miss))


def T5(R, K):
    print("T5 the maxexit>=3 windows: certificate basis ladder (full atom depth K=%d)" % K)
    for r in R:
        if W.maxexit(r["fp"]) < 3:
            continue
        nm, v, sp = target_of(r, K)
        ch, vals, idx, N, vecs, base, walk, M = sp
        const = [[Fraction(1)] * N]
        trials = [("C1a,C1b,C1c", base), ("+const", base + const), ("+walks", base + walk),
                  ("+const+walks", base + const + walk)]
        print("   C=%-5d %-4s maxexit=%d |LE(C)|=%d atoms=%d target=%s"
              % (r["C"], W.cls_of(r["Us"]), W.maxexit(r["fp"]), len(r["fp"]), N, nm))
        print("      support=%s" % sorted(M.items()))
        for lab, bs in trials:
            c, res = qsolve(bs, v)
            print("      %-14s resid=0? %-5s coeffs=%s"
                  % (lab, all(x == 0 for x in res), [str(x) for x in c[:4]]))
        m = masses_from_dump(r)
        print("      sumG=%d sumDELTA=%d swapinv=%s"
              % (sum(W.G(*t) * n for t, n in M.items()),
                 sum(W.DELTA(*t) * n for t, n in M.items()), Q.swapinv(r)))


FACES = dict(T0=T0, T1=T1, T2=T2, T3=T3, T4=T4, T5=T5)


def main():
    face = sys.argv[1] if len(sys.argv) > 1 else "all"
    K = int(sys.argv[2]) if len(sys.argv) > 2 else K_DEFAULT
    t0 = time.time()
    R = W.recs()
    print("windows %d  K=%d" % (len(R), K))
    for k in sorted(FACES):
        if face in (k, "all"):
            FACES[k](R, K)
    print("done %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
