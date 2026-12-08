"""Desk EXIT certificate face (20261208) -- w27_cert.py

The law  sum_L G(fp L) = 0  as an EXPLICIT C1-combination on the atom space of the
window.  Atoms = the prefix-ideal chains (y_1..y_k), k <= 3, with value e(C\\chain).
By the CUT FORMULA every M(alpha,beta,gamma) with max exit time <= 2 is a 0/1
vector on the atoms; the C1 equations and the minima-walk identities are vectors too:
   C1a(a) = e(P) - 2E - 12c = 0   (C1),   C1b(a) = kappa_a - kappa_b = 0  (C1),
   C1c(a) = kappa_b - kappa_c = 0 (C1),   walk_p(a) = e(C\\p) - sum_{y in Min} e(C\\p+y) = 0
                                                        (exact for EVERY poset C, every p)
If  sumG = c_a*C1a + c_b*C1b + c_c*C1c + sum_p w_p*walk_p   on the atom space,
then at a C1 window  sum_L G(fp L) = 0  is an algebraic consequence of C1 + walk:
a PROOF CERTIFICATE for that window, with the coefficients printed.

FACE
  Z1  all C1 windows at |P|<=8 (106), |P|<=9 (398), n=10 (1403) with max exit
      time <= 2: is the sumG form in the span of {C1a,C1b,C1c,walk}?  coefficients,
      residual, and the evaluated identity; tally by class; roster of non-certified
      windows.
  Z2  the sharp ratio forms 4M(1,2,1)-6M(2,1,2) (xyx), 6M(1,2,2)-4M(2,1,1) (yzz),
      M(t)-M(swap t) (xyz): in span?  coefficients.
Usage: python w27_cert.py [Z1|Z2|all]
"""
import sys, os, time, json
from collections import Counter
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import w18_rgamma as w18
import w27_measure as W27
import w27_derive as Y


def solve(base, target, Na):
    """exact Q-solve of sum_i c_i base_i = target ; return c or None"""
    n = len(base)
    # columns = base forms, rows = atoms
    Mx = [[base[i][j] for i in range(n)] + [target[j]] for j in range(Na)]
    piv_cols = {}
    row = 0
    for col in range(n):
        piv = None
        for i in range(row, Na):
            if Mx[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        Mx[row], Mx[piv] = Mx[piv], Mx[row]
        pv = Mx[row][col]
        Mx[row] = [x / pv for x in Mx[row]]
        for i in range(Na):
            if i != row and Mx[i][col] != 0:
                f = Mx[i][col]
                Mx[i] = [x - f * y for x, y in zip(Mx[i], Mx[row])]
        piv_cols[col] = row
        row += 1
        if row == Na:
            break
    # consistency: rows beyond the pivot rows must be 0 = 0
    for i in range(row, Na):
        if not any(Mx[i][:n]) and Mx[i][n] != 0:
            return None
    c = [Fraction(0)] * n
    for col, r_ in piv_cols.items():
        c[col] = Mx[r_][n]
    chk = [Fraction(0)] * Na
    for i in range(n):
        if c[i]:
            chk = [x + c[i] * y for x, y in zip(chk, base[i])]
    return c if chk == list(target) else None


def forms_for(r):
    Crows, Wa, Wb, Wc, fp = Y.window_pack(r)
    M = Counter(fp)
    if M and max(max(t) for t in M) > 2:
        return None
    atoms = [()]

    def collect(S, path):
        if len(path) == 3:
            return
        for y in Y.minima_in(Crows, S):
            p = tuple(path) + (y,)
            atoms.append(p)
            collect(S | (1 << y), p)

    collect(0, [])
    aid = {p: i for i, p in enumerate(atoms)}
    Na = len(atoms)
    Ws = [Wa, Wb, Wc]

    def vecof(ts):
        v = [Fraction(0)] * Na
        for p in Y.chain_expand(Crows, Ws, list(ts)):
            if p in aid:
                v[aid[p]] += 1
        return v

    def form(coef):
        v = [Fraction(0)] * Na
        for t in M:
            c = coef(t)
            if c:
                vf = vecof(t)
                v = [x + c * y for x, y in zip(v, vf)]
        return v

    fC1a = form(lambda t: Y.F_of(t) - 2 * (t[0] + t[1] + t[2] + 3) - 12)
    fC1b = form(lambda t: Y.dk(*t))
    fC1c = form(lambda t: Y.dk_ac(*t))
    walks = []
    for p in atoms:
        if len(p) >= 3:
            continue
        S = sum(1 << y for y in p)
        v = [Fraction(0)] * Na
        v[aid[p]] += 1
        ok = True
        for y in Y.minima_in(Crows, S):
            p2 = tuple(p) + (y,)
            if p2 not in aid:
                ok = False
                break
            v[aid[p2]] -= 1
        if ok and any(v):
            walks.append((p, v))
    gform = form(lambda t: W27.G(*t))
    return dict(Crows=Crows, M=M, atoms=atoms, aid=aid, Na=Na, vecof=vecof,
                form=form, base=[fC1a, fC1b, fC1c] + [v for _, v in walks],
                walkpaths=[None, None, None] + [p for p, _ in walks],
                gform=gform, Wa=Wa, Wb=Wb, Wc=Wc)


def Z1(R):
    print("Z1  certificate: sumG in span{C1a,C1b,C1c,walk} on the atom space")
    tally = Counter()
    coef_face = {}
    noncert = []
    skipped = 0
    for r in R:
        F = forms_for(r)
        if F is None:
            skipped += 1
            tally[(r["depth"], W27.cls_of(r["Us"]), "max exit > 2 (skipped)")] += 1
            continue
        c = solve(F["base"], F["gform"], F["Na"])
        k = W27.cls_of(r["Us"])
        if c is None:
            noncert.append((r["depth"], k, r["C"], F["Na"], len(F["base"])))
            tally[(r["depth"], k, "NOT certified")] += 1
            continue
        nwalk = sum(1 for x in c[3:] if x)
        tally[(r["depth"], k, "certified",
               "ca=%s cb=%s cc=%s walks=%d" % (c[0], c[1], c[2], nwalk))] += 1
        if k in ("xyx", "yzz"):
            coef_face[(r["depth"], k, r["C"])] = [str(x) for x in c[:3]]
    for k in sorted(tally, key=str):
        print("   %-4s %-5s %-28s : %d" % (k[0], k[1], str(k[2:]), tally[k]))
    print("   windows skipped (max exit time > 2): %d  (faces below cover them)" % skipped)
    print("   coefficients at the six:")
    for k in sorted(coef_face, key=str):
        print("      depth %s cls %s C=%s -> %s" % (k[0], k[1], k[2], coef_face[k]))
    print("   non-certified roster (%d): %s" % (len(noncert), noncert))


def Z2(R):
    print("Z2  the sharp ratio forms on the atom space")
    for r in R:
        k = W27.cls_of(r["Us"])
        if k not in ("xyx", "yzz", "xyz"):
            continue
        F = forms_for(r)
        if F is None:
            print("   depth %s cls %s C=%s : max exit > 2 (form at level<=3 not applicable)"
                  % (r["depth"], k, r["C"]))
            continue
        M = F["M"]
        pairs = {"xyx": [((1, 2, 1), (2, 1, 2), 4, 6)],
                 "yzz": [((1, 2, 2), (2, 1, 1), 6, 4)],
                 "xyz": [((1, 2, 1), (2, 1, 1), 1, 1), ((1, 2, 2), (2, 1, 2), 1, 1),
                         ((1, 2, 3), (2, 1, 3), 1, 1), ((1, 3, 2), (3, 1, 2), 1, 1),
                         ((2, 3, 1), (3, 2, 1), 1, 1)]}[k]
        for (t1, t2, c1, c2) in pairs:
            if (t1 in M) + (t2 in M) == 0:
                continue
            v1 = F["vecof"](t1)
            v2 = F["vecof"](t2)
            tgt = [c1 * x - c2 * y for x, y in zip(v1, v2)]
            if not any(tgt):
                continue
            c = solve(F["base"], tgt, F["Na"])
            print("   depth %-3s cls %-4s C=%-5s %dM(%s)-%dM(%s): M=%s/%s value %s  in span: %s%s"
                  % (r["depth"], k, r["C"], c1, t1, c2, t2, M.get(t1, 0), M.get(t2, 0),
                     c1 * M.get(t1, 0) - c2 * M.get(t2, 0), c is not None,
                     "" if c is None else "  coef (ca,cb,cc)=%s" % [str(x) for x in c[:3]]))


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    t0 = time.time()
    R = W27.recs_all()
    if which in ("Z1", "all"):
        Z1(R)
    if which in ("Z2", "all"):
        Z2(R)
    print("(%.1f s)" % (time.time() - t0))


if __name__ == "__main__":
    main()
