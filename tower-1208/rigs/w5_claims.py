"""Desk 5 -- every number asserted in TOWER-WASHOUT-20261206.md, recomputed.

Prints one block; nothing is typed in by hand except the file names.
"""
import json, re, sys
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"

A = [1, 1, 1]
for k in range(3, 16):
    A.append(A[k - 1] + A[k - 3])

print("A000930(n) for n=0..14:", A[:15])

f = json.load(open(OUT + r"\w5-faces.json"))
rows, tot, struct = f["rows"], f["totals"], f["structure"]

print("\n--- faces per |P| (from the production sweep) ---")
print("|P|  pairs      star       gamma      naive  hyp  towers  counter")
for n in range(2, 10):
    r = rows[str(n)]
    print("%3d %10d %10d %10d %6d %4d %7d %8d"
          % (n, r["pairs"], r["star_pass"], r["gamma_pass"], r["naive"],
             r["hyp"], r["hyp_tower"], r["counter"]))
print("TOT %10d %10d %10d %6d %4d %7d %8d"
      % (tot["pairs"], tot["star_pass"], tot["gamma_pass"], tot["naive"],
         tot["hyp"], tot["hyp_tower"], tot["counter"]))

print("\n--- the structural count identities (Q of order n = |P|+1) ---")
ok = True
for n in range(3, 11):
    r = rows[str(n - 1)]
    pn, ph = 3 * A[n] - 2 * A[n - 1], 2 * (A[n] - A[n - 1])
    ok &= (r["naive"] == pn and r["hyp"] == ph)
    print("n=%2d  naive %3d == %3d   hyp %3d == %3d   %s"
          % (n, r["naive"], pn, r["hyp"], ph, "ok" if (r["naive"] == pn and r["hyp"] == ph) else "MISMATCH"))
print("all identities hold:", ok)

print("\n--- structure of the 54 hypotheses ---")
print(struct)

print("\n--- Q-side censuses (independent route) ---")
for n in (8, 9):
    d = json.load(open(OUT + r"\w5-census%d-partial.json" % n))
    print("order %d: posets %d naive %d (A000930=%d) naive_tower %d W_inst %d bad %d"
          % (n, d["stat"]["posets"], d["stat"]["naive"], A[n],
             d["stat"]["naive_tower"], d["stat"]["W_inst"], d["stat"]["W_bad"]))

print("\n--- core order-11 census (bin+core) ---")
txt = open(OUT + r"\w5-core11-OUTPUT.txt").read()
m = re.search(r"parents=(\d+) k=(\d+).*?accepted=(\d+).*?tight=(\d+)", txt)
print("parents=%s k=%s accepted=%s (= A000112(11) 46749427) tight=%s (= A000930(11)-1 = %d)"
      % (m.group(1), m.group(2), m.group(3), m.group(4), A[11] - 1))
c = json.load(open(OUT + r"\w5-core11.json"))
print("witnesses: tight %d tower %d naive %d ; minima %d ; W_inst %d ; W_inst_tower %d ; bad %d"
      % (c["stat"]["tight"], c["stat"]["tower"], c["stat"]["naive"],
         c["stat"]["minima_total"], c["stat"]["W_inst"],
         c["stat"]["W_inst_tower"], c["stat"]["W_bad"]))
print("A000930(11)-A000930(10) =", A[11] - A[10])

print("\n--- derived totals ---")
print("sum of pairs |P|<=8 =", sum(rows[str(n)]["pairs"] for n in range(2, 9)))
print("sum of pairs |P|<=9 =", sum(rows[str(n)]["pairs"] for n in range(2, 10)))
print("predicted hypotheses |P|<=9 =", sum(2 * (A[n] - A[n - 1]) for n in range(3, 11)))
print("predicted naive |P|<=9 =", sum(3 * A[n] - 2 * A[n - 1] for n in range(3, 11)))
