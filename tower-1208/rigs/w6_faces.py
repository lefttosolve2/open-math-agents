"""Desk 6 -- faces table for the forward classification, all orders in one table.

Reads w6-explore{2..9}.json (exhaustive sweeps) and w6-core11.json (|P|=10
tight class) and prints
    |P|=n | pairs | naive Q | D=empty | |D|=1 | D=chain2 | (W)-hyp | towers
plus the A000930 comparisons and the three-branch identity.
"""
import json, os
from fractions import Fraction

A = [1, 1, 1]
while len(A) <= 13:
    A.append(A[-1] + A[-3])

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"
print("A000930:", A)

rows = []
for n in range(2, 10):
    p = os.path.join(OUT, "w6-explore%d.json" % n)
    d = json.load(open(p))
    nv = d["naive"]
    hyp = d["hyp"]
    from collections import Counter
    c = Counter(r["Dsz"] for r in nv)
    pairs = d["stat"]["pairs"]
    tower = sum(1 for r in nv if r["tower"])
    rows.append((n, pairs, len(nv), c.get(0, 0), c.get(1, 0), c.get(2, 0), len(hyp), tower))

print()
print("| P|=n |     pairs | naive Q | D=0 | |D|=1 | D=2 | (W)hyp | towers |")
for r in rows:
    print("| %5d | %9d | %7d | %3d | %5d | %3d | %6d | %6d |" % r)

print()
print("three-branch check:  naive ?= A(n) + 2(A(n+1)-A(n)) + A(n-2) = 3A(n+1)-2A(n)")
ok = True
for r in rows:
    n = r[0]
    pred = 3 * A[n + 1] - 2 * A[n]
    branch = A[n] + 2 * (A[n + 1] - A[n]) + A[n - 2]
    good = (r[2] == pred == branch) and (r[3] == A[n]) and (r[4] == 2 * (A[n + 1] - A[n])) and (r[5] == A[n - 2])
    ok = ok and good
    print("  n=%2d  naive=%3d  pred=%3d  branch=%3d   D0=%3d vs A(n)=%3d   D1=%3d vs 2(A(n+1)-A(n))=%3d   D2=%3d vs A(n-2)=%3d   %s"
          % (n, r[2], pred, branch, r[3], A[n], r[4], 2 * (A[n + 1] - A[n]), r[5], A[n - 2], "OK" if good else "MISMATCH"))
print("all exact:", ok)

print()
print("(W)-hypothesis counts: hyp vs 2(A(n+1)-A(n)):")
print("  ", [(r[0], r[6], 2 * (A[r[0] + 1] - A[r[0]])) for r in rows])

# |P| = 10 tight class
c = json.load(open(os.path.join(OUT, "w6-core11.json")))
print()
print("|P|=10 tight class (order-11 complete census): %d witnesses, hypotheses %d"
      % (len(c), sum(1 for r in c for w in r["wash"] if w["Pint"])))
print("  A000930(11)-A000930(10) =", A[11] - A[10])
