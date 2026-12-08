import sys, os, time, itertools
sys.stdout.reconfigure(errors="replace")
from fractions import Fraction
sys.path.insert(0, os.path.expanduser("C:/Users/user/shop4/data/tower-lemma-1206"))
import w18_rgamma as R
# PARENT DOOR v2: fitted kappa with S_x computed DIRECTLY as sum over LE(Q) of (n+1 - pos_Q(x))
# Q = P + z, z below all of C = P\D, z incomparable to D. |Q| <= 9.
t0 = time.time()

def le_positions_sum(rowsP, n, a, b, c):
    """Return dict x -> sum over LE(Q) of (|Q| - pos(x)) for x in {a,b,c}, mu = #LE(Q).
       pos is 0-indexed; count of elements at positions >= pos(x) = |Q| - pos(x)."""
    N = n + 1  # z = index n
    # rows for Q: rowsQ[i] = bitmask of elements BELOW i in Q
    rowsQ = [row | (1 << n if (i >= a and i in (a,)) else 0) for i, row in enumerate(rowsP)]
    rowsQ = [row for row in rowsP]
    for x in (a, b, c):
        pass
    # z is below every element of C: for each v in C, z below v -> rowsQ[v] |= (1<<n)
    Dmask = (1 << a) | (1 << b) | (1 << c)
    for v in range(n):
        if not (Dmask >> v & 1):
            rowsQ[v] = rowsQ[v] | (1 << n)
    rowsQ.append(0)  # z minimal
    full = (1 << N) - 1
    # DP: (e[mask], possum[mask][x]) where possum = sum over LEs of prefix mask of (# elements in mask at positions >= pos(x))
    # For x in mask: contribution within mask = |{y in mask: pos(y) >= pos(x)}|.
    # Recursion by LAST element appended: prefix m = m' + {y} (y maximal in m).
    # For LEs of m: #elements at pos >= pos(x) = (for x in m') [same count as in m' +1 for y? y is AFTER x] = possum[x](m') + 1; for x==y: |m|.
    e = [0]*(1 << N); e[0] = 1
    ps = [[0]*N for _ in range(1 << N)]  # ps[mask][x] = sum over LE(m) of #(y in mask: pos(y) >= pos(x)); 0 if x not in mask
    for m in range(1, 1 << N):
        s = 0
        for y in range(N):
            if (m >> y & 1) and (rowsQ[y] & m) == 0:  # y maximal in m
                mp = m ^ (1 << y)
                s += e[mp]
                for x in range(N):
                    if x == y:
                        ps[m][x] += e[mp] * bin(m).count("1")
                    elif mp >> x & 1:
                        ps[m][x] += ps[mp][x] + e[mp]
        e[m] = s
    return {x: ps[full][x] for x in (a, b, c)}, e[full]

agree = disagree = dis_ok = tot = 0
events = []
for n in range(4, 9):
    for rows in R.read_bin(n):
        full = (1 << n) - 1
        Mn = [i for i in range(n) if rows[i] == 0]
        if len(Mn) < 3: continue
        eR = [0]*(1 << n); eR[0] = 1
        for m in range(1, 1 << n):
            s = 0
            for i in range(n):
                if (m >> i & 1) and (rows[i] & m) == 0:
                    s += eR[m ^ (1 << i)]
            eR[m] = s
        eP = eR[full]
        for (a, b, c) in itertools.combinations(Mn, 3):
            Cmask = full ^ ((1 << a) | (1 << b) | (1 << c))
            if Cmask == 0: continue
            tot += 1
            A = {x: eR[full ^ (1 << x)] for x in (a, b, c)}
            Ebc = eR[full ^ ((1 << b) | (1 << c))]; Eac = eR[full ^ ((1 << a) | (1 << c))]; Eab = eR[full ^ ((1 << a) | (1 << b))]
            E = Eab + Eac + Ebc
            kd = {a: A[a] - 2*Ebc, b: A[b] - 2*Eac, c: A[c] - 2*Eab}
            S, mu = le_positions_sum(rows, n, a, b, c)
            kf = {x: Fraction(S[x]) - Fraction(n + 1) * A[x] / 3 for x in (a, b, c)}
            pd = (kd[a] == kd[b] == kd[c]); pf = (kf[a] == kf[b] == kf[c])
            if pd == pf: agree += 1
            else:
                disagree += 1
                if eP == 2 * E + 12 * eR[Cmask]:
                    dis_ok += 1
                    if len(events) < 4: events.append((n, rows, (a, b, c), kd, kf, eP, E))
print("windows", tot, "agree", agree, "disagree", disagree, "disagree-with-e-eq", dis_ok)
for ev in events: print("EVENT:", ev)
print("wall %.1fs" % (time.time() - t0))
