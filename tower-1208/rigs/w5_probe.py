"""Desk 5: sanity + scale probe.

(1) check mu_all / e_ideals / e_filters against brute-force linear-extension enumeration
    on every poset of order <= 6 and EVERY ideal D;
(2) count (P,C) pairs = sum_P #downsets(P) for n = 2..9 (gate: |P|<=8 -> 605059);
(3) ideal-count distribution at n = 8, 9.
"""
import sys, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W

LVL = W.LVL
t0 = time.time()

# ---------------- (1) exact identity check against brute force
bad = 0
tested = 0
for n in range(1, 7):
    P = W.read_bin(LVL.format(n), n)
    for rows in P:
        if not W.is_closed(rows):
            print("NOT CLOSED", n, rows)
        idl, mu, nu = W.mu_all(rows)
        # brute force e(J) for all ideals
        for J in idl:
            # e(J) direct: count linear extensions of the induced subposet
            el = [x for x in range(n) if J >> x & 1]
            idx = {x: k for k, x in enumerate(el)}
            sub = []
            for x in el:
                r = 0
                for y in el:
                    if rows[x] >> y & 1:
                        r |= 1 << idx[y]
                sub.append(r)
            subrows = []
            for k, x in enumerate(el):
                subrows.append(sub[k])
            ej = len(W.lin_exts(tuple(subrows))) if el else 1
            # compare with e_ideals
        ei = W.e_ideals(rows, idl)
        ef = W.e_filters(rows)
        full = (1 << n) - 1
        for J in idl:
            el = [x for x in range(n) if J >> x & 1]
            idx = {x: k for k, x in enumerate(el)}
            subrows = []
            for x in el:
                r = 0
                for y in el:
                    if rows[x] >> y & 1:
                        r |= 1 << idx[y]
                subrows.append(r)
            ej = len(W.lin_exts(tuple(subrows))) if el else 1
            tested += 1
            if ei[J] != ej:
                bad += 1
                print("e_ideals MISMATCH", n, rows, J, ei[J], ej)
            U = full ^ J
            el = [x for x in range(n) if U >> x & 1]
            idx = {x: k for k, x in enumerate(el)}
            subrows = []
            for x in el:
                r = 0
                for y in el:
                    if rows[x] >> y & 1:
                        r |= 1 << idx[y]
                subrows.append(r)
            eu = len(W.lin_exts(tuple(subrows))) if el else 1
            if ef[U] != eu:
                bad += 1
                print("e_filters MISMATCH", n, rows, U, ef[U], eu)
        # mu(D) vs brute force gamma-sum ; nu(D,r) vs brute force
        for D in idl:
            mub = W.mu_bruteforce(rows, D)
            if mu[D] != mub:
                bad += 1
                print("mu MISMATCH", n, rows, D, mu[D], mub)
            LE = W.lin_exts(rows)
            for r in range(n):
                if not (D >> r & 1):
                    continue
                nb = 0
                for L in LE:
                    g = 0
                    for x in L:
                        if D >> x & 1:
                            g += 1
                        else:
                            break
                    # z before r : gaps t <= min(pos(r), g)
                    posr = L.index(r)
                    nb += min(posr, g) + 1
                if mu[D] - nu[D][r] != nb:
                    bad += 1
                    print("nu MISMATCH", n, rows, D, r, mu[D] - nu[D][r], nb)
print("identity checks: %d e-values, bad=%d  (%.1fs)" % (tested, bad, time.time() - t0))

# ---------------- (2) pair counts
tot = 0
for n in range(2, 10):
    P = W.read_bin(LVL.format(n), n)
    s = 0
    hist = {}
    for rows in P:
        k = len(W.ideals(rows))
        hist[k] = hist.get(k, 0) + 1
        s += k
    tot += s
    if n <= 8:
        print("n=%d posets=%d downsets=%d  cumulative<=n %d   [%.1fs]" % (n, len(P), s, tot, time.time() - t0))
    else:
        mx = max(hist)
        print("n=%d posets=%d downsets=%d   max #downsets=%d  [%.1fs]" % (n, len(P), s, mx, time.time() - t0))
print("GATE |P|<=8 pairs =", tot - s, " (desk4: 605059) ; |P|<=9 =", tot, "(desk4 |P|<=8 = 605059)")
