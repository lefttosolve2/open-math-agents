import sys, os, struct, time, itertools
sys.stdout.reconfigure(errors="replace")
from fractions import Fraction
# PARENT DOOR for spark's 177-window kappa predicate-divergence face.
# defined kappa: k_a = A_a - 2E_bc  (Prop C1, GAMMA memo)
# fitted  kappa: k_x = fullS_x - (n+1)*A_x/3, fullS_x = n + e(P)*sum_y lam_P(x,y)
# face owed: agree 23,703 / disagree 177, all disagreements fail e = 2E + 12c
sys.path.insert(0, os.path.expanduser("C:/Users/user/shop4/data/tower-lemma-1206"))
import w18_rgamma as R

t0 = time.time()
BIN = os.path.expanduser("C:/Users/user/shop4/data/fence-1206")

def read_level(n):
    return R.read_bin(n)

def e_le(rows, n):
    # mask DP: e[mask] = #LE of induced subposet on mask
    full = 1 << n
    e = [0]*full; e[0] = 1
    below = rows  # rows[i] = bitmask of elements BELOW i (fence-bin convention)
    for m in range(1, full):
        s = 0
        for i in range(n):
            if m >> i & 1 and (below[i] & m) == 0:
                s += e[m ^ (1 << i)]
        e[m] = s
    return e

def pair_before(rows, n, e):
    # cnt[x][y] = #LE(P) where x precedes y  (x!=y)
    full = 1 << n
    cnt = [[0]*n for _ in range(n)]
    for m in range(1, full):
        # x maximal in m contributes: LE ending with x: e(m) suffix... count pairs via:
        # for each mask m (an initial segment), element x NOT in m minimal-in-complement? Use:
        pass
    # simpler: cnt[x][y] = sum over masks m containing y not x, m ideal: e(m)*e(P\m with x minimal first)
    # do direct DP: pos(x) sum via suffix: fullS_x = n + sum_{y!=x} #(x before y)
    # #(x before y) = sum over ideals m: e(m) * #(LE(P\m) with x first and y after) ... heavy.
    # Use identity: #(x before y) = sum over ideals m with y in m, x not in m: e(m)*e(P\m)*[x minimal of P\m]
    for x in range(n):
        for y in range(n):
            if x == y: continue
            s = 0
            for m in range(1, full):
                if (m >> x & 1) and not (m >> y & 1):
                    if e[m] == 0: continue
                    comp = (full-1) ^ m
                    ideal = all((rows[i] & m) == rows[i] for i in range(n) if m >> i & 1)
                    if not ideal: continue
                    if (rows[y] & comp) != 0: continue  # y minimal of complement
                    s += e[m] * e[comp]
            cnt[x][y] = s
    return cnt

agree = disagree = 0
disagree_e_ok = 0
tot = 0
examples = []
for n in range(4, 9):
    for rows in read_level(n):
        full = (1 << n) - 1
        e = e_le(rows, n)
        eP = e[full]
        Mn = [i for i in range(n) if rows[i] == 0]
        if len(Mn) < 3: continue
        cnt = pair_before(rows, n, e)
        for (a,b,c) in itertools.combinations(Mn, 3):
            Cmask = full ^ ((1<<a)|(1<<b)|(1<<c))
            if Cmask == 0: continue
            tot += 1
            A = {x: e[full ^ (1<<x)] for x in (a,b,c)}
            Ebc = e[full ^ ((1<<b)|(1<<c))]; Eac = e[full ^ ((1<<a)|(1<<c))]; Eab = e[full ^ ((1<<a)|(1<<b))]
            E = Eab + E_ac if False else Eab + Eac + Ebc
            kd = {a: A[a]-2*Ebc, b: A[b]-2*Eac, c: A[c]-2*Eab}
            fullS = {x: eP + sum(cnt[x][y] for y in range(n) if y != x) for x in (a,b,c)}
            kf = {x: Fraction(fullS[x]) - Fraction(n+1)*A[x]/3 for x in (a,b,c)}
            pred_d = (kd[a]==kd[b]==kd[c])
            pred_f = (kf[a]==kf[b]==kf[c])
            if pred_d == pred_f: agree += 1
            else:
                disagree += 1
                eq_ok = (eP == 2*E + 12*e[Cmask])
                if eq_ok:
                    disagree_e_ok += 1
                    if len(examples) < 5: examples.append((n, rows, (a,b,c), kd, kf))
print("windows", tot, "agree", agree, "disagree", disagree, "disagree-with-e-equation", disagree_e_ok)
for ex in examples: print("EVENT:", ex)
print("wall %.1fs" % (time.time()-t0))
