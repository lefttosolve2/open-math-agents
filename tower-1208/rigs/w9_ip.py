"""Desk 9 -- W3: anti2 integer-relaxation enumeration (no external solver).

Question: is the exit-sign system (5)-(7) + star bounds INFEASIBLE over the
nonnegative integers (with the side conditions c>=1, c<=L<=min(A,B), 1<=LeC<=c)?
Displayed system (mu = e+A+B+2c):
  S1a  2e + 2B > A + 2c        (sigma(a) > 2/3)
  S1b  2e + 2A > B + 2c        (sigma(b) > 2/3)
  S2   2e > A + B + 8c         (desk7 summed star bound)
  AB   (5A + c <= e + B) or (2e >= A + B + c)     ((a,b)-pair exits)
  AC   for d in {a,b}:  dn: 2A + 3L + 7c <= e + B  /  up: 3L + 3LeC <= 2e+2A+2B+4c
Enumerates all (c,A,B,e) in a bounded box, reports the feasible set: size,
smallest members, and the (6,3)-family line e=15c, A=2c, B=5c.
Cross-checks against the REALIZABLE tuples dumped from the |P|<=8 census
(w9-ip-tuples.json): feasible-and-realizable = survivor candidates (all die at
pairs OUTSIDE this system: gap-sum / CC-tilt).
Usage: python w9_ip.py [cmax=8] [amax=40] [emax=300]
"""
import sys, json, os
from itertools import product

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def feasible(c, A, B, e):
    mu = e + A + B + 2 * c
    if not (2 * e + 2 * B > A + 2 * c):
        return False
    if not (2 * e + 2 * A > B + 2 * c):
        return False
    if not (2 * e > A + B + 8 * c):
        return False
    ab = (5 * A + c <= e + B) or (2 * e >= A + B + c)
    if not ab:
        return False
    # (a,c) and (b,c) systems: a solution exists iff some L in [c,min(A,B)],
    # LeC in [1,c] satisfies dn or up (checked at the extremal L=c, LeC=1)
    for (X, Y) in ((A, B), (B, A)):
        dn = 2 * X + 3 * c + 7 * c <= e + Y            # L=c
        up = 3 * c + 3 * 1 <= 2 * e + 2 * A + 2 * B + 4 * c   # L=c,LeC=1
        if not (dn or up):
            return False
    return True


def main(cmax=8, amax=40, emax=300):
    sols = []
    for c in range(1, cmax + 1):
        for A in range(c, amax + 1):
            for B in range(c, amax + 1):
                e0 = max(A + B + 4 * c + 1, (A + B + 8 * c) // 2 + 1)
                for e in range(e0, emax + 1):
                    if feasible(c, A, B, e):
                        sols.append((c, A, B, e))
                        break      # keep minimal e per (c,A,B)
    fam = [s for s in sols if s[1] == 2 * s[0] and s[2] == 5 * s[0]
           and s[3] == 15 * s[0]]
    res = dict(box=(cmax, amax, emax), feasible_count=len(sols),
               smallest=sorted(sols, key=lambda s: (s[3], s[0]))[:12],
               six3_line=fam[:8])
    tp = os.path.join(OUT, "w9-ip-tuples.json")
    if os.path.exists(tp):
        real = set(tuple(t) for t in json.load(open(tp)))
        inter = [s for s in sols if (s[0], s[1], s[2], s[3]) in real]
        res["realizable_intersection"] = len(inter)
        res["realizable_samples"] = inter[:12]
    print(json.dumps(res, indent=1))
    json.dump(res, open(os.path.join(OUT, "w9-ip.json"), "w"))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 8,
         int(sys.argv[2]) if len(sys.argv) > 2 else 40,
         int(sys.argv[3]) if len(sys.argv) > 3 else 300)
