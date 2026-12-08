r"""Desk 6b -- faces aggregation for the FORWARD classification memo.

Merges:
  w6-explore{2..9}.json   (desk 6 exhaustive (P,D) sweeps, |P| = 2..9)
  w6b-order10-partial10.json  (desk 6b |P| = 10 sweep, incl. sieve + C-tower cols)
  w6-core11.json          (|P| = 10 tight class via order-11 core census)
  w6b-core12.json         (|P| = 11 tight class via order-12 core census), if present
Prints the faces table with the forward-shape columns and the structural
predictions  naive = 3A(n+1)-2A(n),  D0 = A(n), D1 = 2(A(n+1)-A(n)),
D2 = A(n-2), hyp = 2(A(n+1)-A(n)), all towers.

Usage: python w6b_faces.py
"""
import json, os
from collections import Counter

A = [1, 1, 1]
while len(A) <= 14:
    A.append(A[-1] + A[-3])

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"

print("A000930:", A[:14])
print()
hdr = "|P| | pairs | naiveQ | D=0 | |D|=1 | chain2 | hyp | hyp_tow | C=tower(naive) | C2bad | C3bad | sieveAll | sieveNT | pred naive | pred hyp"
print(hdr)
rows = []
for n in range(2, 10):
    d = json.load(open(os.path.join(OUT, "w6-explore%d.json" % n)))
    nv, hyp, st = d["naive"], d["hyp"], d["stat"]
    c = Counter(r["Dsz"] for r in nv)
    rows.append((n, st["pairs"], len(nv), c.get(0, 0), c.get(1, 0), c.get(2, 0),
                 len(hyp), st["hyp_tower"], "-", 0, 0, "-", "-"))
p10 = os.path.join(OUT, "w6b-lean10-partial10.json")
if os.path.exists(p10):
    d = json.load(open(p10))
    st = d["stat"]
    c = st.get("D_shapes", {}) if isinstance(st.get("D_shapes"), dict) else {}
    rows.append((10, st["pairs"], st["naive"], c.get("empty", 0), c.get("pt", 0),
                 c.get("chain2", 0), st["hyp"], st["hyp_ok"], st["naive_C_tower"],
                 st["c2_bad"], st["c3_bad"], st["sieve_all_pass"],
                 st["sieve_all_pass_nontower"]))
    print("  [lean10 coverage: %d/%d bases]" % (d["cursor"], 2567284))
for r in rows:
    n = r[0]
    predN = 3 * A[n + 1] - 2 * A[n]
    predH = 2 * (A[n + 1] - A[n])
    print("| %2d | %9s | %6s | %4s | %5s | %6s | %4s | %7s | %14s | %5s | %5s | %10s | %8s | %12s | %8s"
          % (r[0], r[1], r[2], r[3], r[4], r[5], r[6], r[7], r[8], r[9], r[10],
             r[11], r[12], predN, predH))

print()
print("exactness at n<=9 (from desk 6 sweeps) and n=10 (from w6b sweep, if complete):")
for r in rows:
    n = r[0]
    predN = 3 * A[n + 1] - 2 * A[n]
    predH = 2 * (A[n + 1] - A[n])
    okN = r[2] == predN
    okD0 = r[3] == A[n]
    okD1 = r[4] == predH
    okD2 = r[5] == A[n - 2]
    okH = r[6] == predH
    print("  n=%2d  naive %s(=%s)  D0 %s(=%s)  D1 %s(=%s)  D2 %s(=%s)  hyp %s(=%s)  %s"
          % (n, r[2], predN, r[3], A[n], r[4], predH, r[5], A[n - 2], r[6], predH,
             "OK" if all([okN, okD0, okD1, okD2, okH]) else "pending/partial"))

# core layers
for name, tag in [("w6-core11.json", "|P|=10 tight (order 11)"),
                  ("w6b-core12.json", "|P|=11 tight (order 12)")]:
    p = os.path.join(OUT, name)
    if not os.path.exists(p):
        print("\n%s: not yet computed" % tag)
        continue
    c = json.load(open(p))
    hyp = sum(1 for r in c for w in r["wash"] if w["Pint"])
    print("\n%s: %d witnesses, washing minima %d, expected A(n+1)-A(n) = %s"
          % (tag, len(c), hyp, A[11] - A[10] if "11" in name else A[12] - A[11]))
