import sys, itertools, time
sys.stdout.reconfigure(errors="replace")
# PARENT DOOR for desk L: DIRECT LE-enumeration sigma for k-element antichain windows.
# sigma_direct(x) = fraction of LEs(Q) in which x is EARLIEST among D. Compare to mass form.
t0 = time.time()

def all_posets(n):
    N = n*(n-1)//2
    for bits in range(1 << N):
        R = [[False]*n for _ in range(n)]
        k = 0
        for i in range(n):
            for j in range(i+1, n):
                if bits >> k & 1:
                    R[i][j] = True
                k += 1
        ok = True
        for i in range(n):
            for j in range(n):
                if R[i][j]:
                    for m in range(n):
                        if R[j][m] and not R[i][m]:
                            ok = False; break
                        if R[m][i] and not R[m][j]:
                            ok = False; break
            if not ok: break
        if not ok: continue
        for i in range(n):
            if R[i][i]: ok = False; break
        if ok: yield R

def le_list(R, n):
    succ = [[j for j in range(n) if R[i][j]] for i in range(n)]
    indeg = [sum(1 for i in range(n) if R[i][j]) for j in range(n)]
    out = []
    def bt(used, deg, path):
        if len(path) == n:
            out.append(tuple(path)); return
        for v in range(n):
            if not used[v] and deg[v] == 0:
                used[v] = True
                for w in succ[v]: deg[w] -= 1
                bt(used, deg, path+[v])
                for w in succ[v]: deg[w] += 1
                used[v] = False
    bt([False]*n, indeg[:], [])
    return out

tot = {k: {"nwin":0, "le13":0, "le12":0, "surv":0, "mins":None} for k in (3,4,5)}
mass_agree = 0; mass_fail = 0
for n in range(3, 8):
    pos = list(all_posets(n))
    for R in pos:
        # find antichain D of size k
        for k in (3,4,5):
            for D in itertools.combinations(range(n), k):
                if any(R[D[i]][D[j]] or R[D[j]][D[i]] for i in range(k) for j in range(i+1,k)):
                    continue
                # window D with C = P\D, all 2^(n-k) orientations: too many at n=7; take C = all remaining as chain-free?
                # use the shop-standard window enumeration: for remaining set, enumerate relations among C only
                C = [v for v in range(n) if v not in D]
                m = len(C)
                NC = m*(m-1)//2
                for bits in range(1 << NC):
                    RR = [row[:] for row in R]
                    kk = 0
                    ok = True
                    for a in range(m):
                        for b in range(a+1, m):
                            rel = bits >> kk & 1
                            kk += 1
                            if rel: RR[C[a]][C[b]] = True
                            else: RR[C[b]][C[a]] = True
                    # check transitivity involving C pairs (D relations fixed by poset already)
                    for i in range(n):
                        for j in range(n):
                            if RR[i][j]:
                                for q in range(n):
                                    if RR[j][q] and not RR[i][q]: ok = False; break
                                    if RR[q][i] and not RR[q][j]: ok = False; break
                        if not ok: break
                    if not ok: continue
                    # window (P=RR on n, D): require D an antichain AND each d in D not comparable... D stays antichain (relations among D fixed, C-D relations fixed by base poset R)
                    LES = le_list(RR, n)
                    mu = len(LES)
                    sig = []
                    for x in D:
                        first = sum(1 for L in LES if L.index(x) == min(L.index(y) for y in D))
                        sig.append(first/mu)
                    rec = tot[k]
                    rec["nwin"] += 1
                    mn = min(sig)
                    if rec["mins"] is None or mn < rec["mins"]: rec["mins"] = mn
                    if any(s <= 1/3 for s in sig): rec["le13"] += 1
                    if any(s <= 1/2 for s in sig): rec["le12"] += 1
                    if all(s in (1/3,2/3) for s in sig):
                        rec["surv"] += 1
                if k == 4: break   # only k=3,4 at n=7 to bound runtime; k=5 at n<=6
            if n == 7 and k == 4: break
for k in (3,4,5):
    print("k=%d DIRECT: %s" % (k, tot[k]))
print("wall %.0fs" % (time.time()-t0))
