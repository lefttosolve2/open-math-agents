"""Per-order faces for the Gap-A / K6 memo.  Prints one line per n (no cumulation)."""
import sys
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction
from collections import Counter

LVL = r"C:\Users\user\shop4\data\fence-1206\lvl{}.bin"


def sub(rows, keep):
    new = []
    for v in keep:
        m = 0
        for j, u in enumerate(keep):
            if rows[v] >> u & 1:
                m |= 1 << j
        new.append(m)
    return new


def cnt(rows):
    return 1 if not rows else tl.pair_counts(rows)[0]


def ident_faces(N=8):
    print("=== three-minima identity faces, per n ===")
    tot = Counter()
    for n in range(4, N + 1):
        P = tl.read_bin(LVL.format(n), n)
        s = Counter()
        for rows in P:
            mn = [i for i in range(n) if rows[i] == 0]
            if len(mn) != 3:
                continue
            s["k"] += 1
            E, Nm = tl.pair_counts(rows)
            T = [cnt(sub(rows, [v for v in range(n) if v != mn[i]])) for i in range(3)]
            R = {}
            for i in range(3):
                for j in range(i + 1, 3):
                    R[(i, j)] = cnt(sub(rows, [v for v in range(n) if v not in (mn[i], mn[j])]))
            Z = [0, 0, 0]; X = 0
            for i in range(3):
                keep = [v for v in range(n) if v != mn[i]]
                sp = sub(rows, keep)
                for t, v in enumerate(keep):
                    if sp[t] == 0 and v not in mn:
                        Z[i] += 1
                        X += cnt(sub(rows, [u for u in range(n) if u not in (mn[i], v)]))
            s["X>0"] += X > 0
            s["X=0"] += X == 0
            s["allZm"] += all(z > 0 for z in Z)
            s["someZm0"] += any(z == 0 for z in Z)
            s["allZm0"] += all(z == 0 for z in Z)
            for k in s:
                tot[k] += 0
        print(f"n={n}: {dict(s)}")
    print()


def k6_faces(N=8):
    def prep(Rrows):
        m = len(Rrows); size = 1 << m; full = size - 1
        up = tl.up_masks(Rrows)
        ordD = [0] * size; ordU = [0] * size
        IDP = [0]; IDQ = [0]
        isdown = bytearray(size); isdown[0] = 1
        for S in range(1, size):
            b = S & -S; i = b.bit_length() - 1; prev = S ^ b
            od = ordD[prev] | Rrows[i]; ordD[S] = od
            if od & (full ^ S) == 0:
                IDP.append(S); isdown[S] = 1
            ou = ordU[prev] | up[i]; ordU[S] = ou
            if ou & (full ^ S) == 0:
                IDQ.append(S)
        P = [0] * size; P[0] = 1
        for I in IDP[1:]:
            t = 0; s = I
            while s:
                b = s & -s; i = b.bit_length() - 1; s ^= b
                if up[i] & I == 0:
                    t += P[I ^ b]
            P[I] = t
        F = [0] * size; F[0] = 1
        for U in IDQ[1:]:
            t = 0; s = U
            while s:
                b = s & -s; i = b.bit_length() - 1; s ^= b
                if Rrows[i] & U == 0:
                    t += F[U ^ b]
            F[U] = t
        w = [0] * size
        for J in IDP:
            w[J] = P[J] * F[full ^ J]
        mu = w[:]
        for i in range(m):
            bit = 1 << i
            for S in range(size):
                if S & bit:
                    mu[S] += mu[S ^ bit]
        return isdown, mu, P[full]

    def build_Q(Rrows, m, Ap, Bp, full):
        Cc = full ^ (Ap | Bp)
        A = Ap | Cc; B = Bp | Cc
        rows = [0, 0]
        rows += [((Rrows[k] << 2) | (1 if (A >> k) & 1 else 0) | (2 if (B >> k) & 1 else 0))
                 for k in range(m)]
        return rows

    def induced(rows, keep):
        out = []
        for v in keep:
            r = 0
            for t, u in enumerate(keep):
                if rows[v] >> u & 1:
                    r |= 1 << t
            out.append(r)
        return out

    print("=== K6 faces, per n ===")
    for n in range(3, N + 1):
        m = n - 2
        s = Counter()
        for Rrows in tl.read_bin(LVL.format(m), m):
            isdown, mu, e = prep(Rrows)
            if not e:
                continue
            size = 1 << m; full = size - 1
            mnR = [i for i in range(m) if Rrows[i] == 0]
            downs = [D for D in range(size) if isdown[D]]
            for Ap in downs:
                comp = full ^ Ap
                Bp = comp
                while True:
                    if isdown[Bp] and Ap <= Bp:
                        s["pairs"] += 1
                        Q = build_Q(Rrows, m, Ap, Bp, full)
                        cq = tl.classify(Q)
                        if len(mnR) >= 2:
                            s["minR2"] += 1
                            s["both"] += bool(Ap and Bp)
                            s["one"] += bool(Ap) ^ bool(Bp)
                            s["none"] += (not Ap and not Bp)
                            s["naive_minR2"] += cq["naive"]
                        if not Ap and not Bp:
                            s["case1"] += 1
                            s["case1_half"] += Fraction(cq["N"][0][1], cq["T"]) == Fraction(1, 2)
                        if Ap and Bp and len(mnR) >= 2:
                            m1 = [x for x in mnR if Ap >> x & 1]
                            m2 = [x for x in mnR if Bp >> x & 1]
                            if len(m1) == 1 and len(m2) == 1:
                                s["caseC_singletons"] += 1
                                twa, _ = tl.is_tower(induced(Q, [v for v in range(1, n)]))
                                twb, _ = tl.is_tower(induced(Q, [0] + list(range(2, n))))
                                s["caseC_both_towers"] += bool(twa and twb)
                    if Bp == 0:
                        break
                    Bp = (Bp - 1) & comp
        print(f"n={n}: {dict(s)}")


if __name__ == "__main__":
    ident_faces(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
    k6_faces(int(sys.argv[2]) if len(sys.argv) > 2 else 8)
