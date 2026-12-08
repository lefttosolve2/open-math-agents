"""Desk 5 -- structural formulas for the wash-out faces, checked against the sweep.

A000930 : towers(n) = #{ordinal sums of n blocks in {point, V3}}.
For Q of order n a tower,  |Min(Q)| = 1 if its first block is a point, else 2, and
the (P,C) descriptions of Q are: one per minimum (P = Q-z, C = up(z)), plus one
extra when the first block is V3 (either antichain element can be the chain
bottom: C = {other element} union rest).  Hence

    #(P,C) with Q naive-tight of order n   = 3*A(n) - 2*A(n-1)
    #(W) hypotheses at |P| = n-1           = 2*(A(n) - A(n-1))

Both are checked here against the computed sweep values (w5-faces.json).
"""
import json, sys
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")

A = [1, 1, 1]
for k in range(3, 16):
    A.append(A[k - 1] + A[k - 3])

f = json.load(open(r"C:\Users\user\shop4\data\tower-lemma-1206\w5-faces.json"))
rows = f["rows"]
print("| Q order n | towers A(n) | first block V3 | naive Q (computed) | 3A(n)-2A(n-1) "
      "| W_hyp (computed) | 2(A(n)-A(n-1)) |")
ok = True
for n in range(3, 11):          # n = |Q|
    r = rows[str(n - 1)]        # sweep row for |P| = n-1
    pred_naive = 3 * A[n] - 2 * A[n - 1]
    pred_hyp = 2 * (A[n] - A[n - 1])
    good = (r["naive"] == pred_naive and r["hyp"] == pred_hyp)
    ok = ok and good
    print("| %d | %d | %d | %d | %d | %d | %d | %s"
          % (n, A[n], A[n] - A[n - 1], r["naive"], pred_naive, r["hyp"], pred_hyp,
             "ok" if good else "MISMATCH"))
print("\ntotals: naive %d  hyp %d  towers %d"
      % (sum(rows[str(n)]["naive"] for n in range(2, 10)),
         sum(rows[str(n)]["hyp"] for n in range(2, 10)),
         sum(rows[str(n)]["hyp_tower"] for n in range(2, 10))))
print("formulas hold at every order 3..10:", ok)
print("predicted total hypotheses |P|<=9:", sum(2 * (A[n] - A[n - 1]) for n in range(3, 11)))
