"""Machine check of the structural cores of the two reductions (hypothesis-free).

(A5 core)  No poset with |Min(Q)| >= 3 has *all* of its one-element deletions
           Q-m (m a minimum) towers.  This is exactly the finite shadow of the
           A5 proof: steps 1-3 use nothing about naive-tightness except
           "Q-m is a tower for every minimum m".
(K3 core)  For every two-minima Q with Q-a and Q-b both towers:
           either |Min(R)| = 1, or lambda(a,b) = 1/2 (the K2 shape).

Both are checked on every poset / two-minima poset of order <= N.
"""
import sys
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import tl
from fractions import Fraction
from collections import Counter

LVL = r"C:\Users\user\shop4\data\fence-1206\lvl{}.bin"


def induced(rows, keep):
    out = []
    for v in keep:
        r = 0
        for t, u in enumerate(keep):
            if rows[v] >> u & 1:
                r |= 1 << t
        out.append(r)
    return out


def core_A5(N=8):
    st = Counter(); bad = []
    for n in range(4, N + 1):
        for rows in tl.read_bin(LVL.format(n), n):
            mn = [i for i in range(n) if rows[i] == 0]
            if len(mn) < 3:
                continue
            st["posets_min_ge3"] += 1
            all_towers = True
            details = []
            for m in mn:
                P = induced(rows, [v for v in range(n) if v != m])
                tw, types = tl.is_tower(P)
                nmn = len(tl.minmax(P)[0])
                details.append((m, tw, nmn, types))
                if not tw:
                    all_towers = False
            if all_towers:
                st["ALL_DELETIONS_TOWERS"] += 1
                if len(bad) < 5:
                    bad.append((n, tuple(rows), details))
        print(f"  n={n}: |Min|>=3 so far {st['posets_min_ge3']}, "
              f"all-deletions-tower {st['ALL_DELETIONS_TOWERS']}", flush=True)
    print("A5 core:", dict(st))
    for b in bad:
        print("   ", b)


def core_K3(N=8):
    st = Counter(); bad = []
    for n in range(3, N + 1):
        m = n - 2
        for Rrows in tl.read_bin(LVL.format(m), m):
            e = tl.pair_counts(Rrows)[0] if m else 1
            if not e:
                continue
            size = 1 << m; full = size - 1
            up = tl.up_masks(Rrows)
            ordD = [0] * size; ordU = [0] * size
            isdown = bytearray(size); isdown[0] = 1
            IDP = [0]
            for S in range(1, size):
                b = S & -S; i = b.bit_length() - 1; prev = S ^ b
                od = ordD[prev] | Rrows[i]; ordD[S] = od
                if od & (full ^ S) == 0:
                    IDP.append(S); isdown[S] = 1
            downs = [D for D in range(size) if isdown[D]]
            mnR = [i for i in range(m) if Rrows[i] == 0]
            for Ap in downs:
                comp = full ^ Ap
                Bp = comp
                while True:
                    if isdown[Bp] and Ap <= Bp:
                        Cc = full ^ (Ap | Bp)
                        A = Ap | Cc; B = Bp | Cc
                        Q = [0, 0] + [((Rrows[k] << 2) | (1 if (A >> k) & 1 else 0)
                                       | (2 if (B >> k) & 1 else 0)) for k in range(m)]
                        Qa = induced(Q, [v for v in range(1, n)])
                        Qb = induced(Q, [0] + list(range(2, n)))
                        ta = tl.is_tower(Qa)[0]
                        tb = tl.is_tower(Qb)[0]
                        if ta and tb:
                            st["both_towers"] += 1
                            if len(mnR) == 1:
                                st["minR1"] += 1
                            else:
                                st["minR_ge2"] += 1
                                cq = tl.classify(Q)
                                lam = Fraction(cq["N"][0][1], cq["T"])
                                if lam == Fraction(1, 2):
                                    st["minR_ge2_lam_half"] += 1
                                else:
                                    st["K3_BAD"] += 1
                                    if len(bad) < 6:
                                        bad.append((n, tuple(Rrows), Ap, Bp, str(lam)))
                    if Bp == 0:
                        break
                    Bp = (Bp - 1) & comp
        print(f"  n={n}: both-towers {st['both_towers']} (minR=1 {st['minR1']}, "
              f"minR>=2 {st['minR_ge2']} of which lam=1/2 {st['minR_ge2_lam_half']})",
              flush=True)
    print("K3 core:", dict(st))
    for b in bad:
        print("   ", b)


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    core_A5(N)
    core_K3(N)
