"""Automorphism probe: does every NON-TWIN corner carry an automorphism of P swapping a,b?"""
import sys, itertools, time
import w15r2_quant2 as W
from w16_alpha1 import upper_in_C

def auto_swap(rows, a, b):
    n = len(rows)
    rel = set()
    for i in range(n):
        r = rows[i]
        while r:
            bb = r & -r
            j = bb.bit_length() - 1
            r ^= bb
            rel.add((j, i))
    rest = [i for i in range(n) if i not in (a, b)]
    for p in itertools.permutations(rest):
        m = {a: b, b: a}
        for k, v in enumerate(rest):
            m[v] = p[k]
        if all((m[x], m[y]) in rel for (x, y) in rel):
            return True
    return False

def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    t0 = time.time()
    tot = nt = hits = 0
    for n in range(3, PMAX + 1):
        c_n = nt_n = h_n = 0
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            full = (1 << n) - 1
            F = W.efilt(rows)
            E = e[full]
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = full ^ C
                if bin(D).count('1') != 2:
                    continue
                a, b = [i for i in range(n) if D >> i & 1]
                if (rows[a] >> b & 1) or (rows[b] >> a & 1):
                    continue
                A = F[full ^ (1 << a)]
                B = F[full ^ (1 << b)]
                c = F[C]
                if not (A == B and E == A + 4 * c):
                    continue
                tot += 1
                c_n += 1
                if upper_in_C(rows, C, a) == upper_in_C(rows, C, b):
                    continue
                nt += 1
                nt_n += 1
                if auto_swap(rows, a, b):
                    hits += 1
                    h_n += 1
        print("  n=%d corners %d non-twin %d automorphic %d t=%.1f" % (n, c_n, nt_n, h_n, time.time() - t0))
    print("AUTO corners<=%d: %d ; non-twin %d ; automorphism-swapping-a,b %d" % (PMAX, tot, nt, hits))

main()
