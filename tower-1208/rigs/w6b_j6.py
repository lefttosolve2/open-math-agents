r"""Desk 6b -- J6 census: the mass identity mu(A) = k * e(R) rigidity.

For every poset R of order <= nmax, every nonempty ideal A:
  k=2  :  mu_R(A) == 2 e(R)  <=>  A = {a}, a the UNIQUE minimum of R
  k=1  :  mu_R(A) ==  e(R)   <=>  A = full (R itself, filter=empty? A=full gives
                                  mu= e(R)+... check) -- recorded, not claimed
  k=3  :  mu_R(A) == 3 e(R)  -- shape of A recorded (V3-side ideals?)
Prints counterexample counts for the k=2 characterization (the lemma used by
Thm 3.1/3.3 of the forward memo) + counts.

Usage: python w6b_j6.py <nmax>
"""
import sys, json, time
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_lib as W
import w5_fast as F
import tl
from w5_sweep3 import prep

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"


def run(nmax):
    st = dict(triples=0, k2=0, k2_singleton_uniquemin=0, k2_bad=0,
              k1=0, k1_full=0, k1_bad=0, k3=0, k3_shapes={}, hist2e={})
    bad = []
    for n in range(1, nmax + 1):
        P = W.read_bin(W.LVL.format(n), n)
        for rows in P:
            s = prep(rows)
            full, idl, mu, eR = s["full"], s["idl"], s["mu"], s["eP"]
            mins = [i for i in range(n) if rows[i] == 0]
            for A in idl:
                if A == 0:
                    continue
                st["triples"] += 1
                M = mu[A]
                if M == 2 * eR:
                    st["k2"] += 1
                    ok = (bin(A).count("1") == 1 and len(mins) == 1
                          and (A & (1 << mins[0])) != 0)
                    if ok:
                        st["k2_singleton_uniquemin"] += 1
                    else:
                        st["k2_bad"] += 1
                        if len(bad) < 40:
                            bad.append((n, tuple(rows), bin(A)))
                if M == eR:
                    st["k1"] += 1
                    if A == full:
                        st["k1_full"] += 1
                if M == 3 * eR:
                    st["k3"] += 1
                    k = bin(A).count("1")
                    st["k3_shapes"][k] = st["k3_shapes"].get(k, 0) + 1
        print("n=%d %s  bad=%d" % (n, {k: v for k, v in st.items() if k != "k3_shapes"}, len(bad)), flush=True)
    print("J6 RESULT", json.dumps(st, sort_keys=True))
    print("k2 counterexamples:", bad[:20])
    json.dump(dict(st=st, bad=bad), open(os.path.join(OUT, "w6b-j6.json"), "w"))
    return st


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
