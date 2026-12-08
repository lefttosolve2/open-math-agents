"""Desk R2A -- faces: (a) the L1 core on star-clean windows, (b) desk-10 named instances.
Usage: python w15r2_faces.py [PMAX]
"""
import sys, json, time
from fractions import Fraction
import w15r2_quant2 as W

GRID = W.GRID


def core_face(PMAX=6):
    """F4b: for every star-clean window with a D-antichain and quantized sigma,
    the (a,b)-pairs must be OFF grid (else L1 contradicts sigma in {1/3,2/3}).
    Also: full pair histogram of D-antichain star-clean windows."""
    t0 = time.time()
    st = dict(win=0, anti=0, sigquant=0, sigquant_abgrid=0, L1_ab=0)
    for n in range(1, PMAX + 1):
        for rows in W.read_bin(n):
            idl, isid, e, up = W.masks_tables(rows)
            rel = W.rel_pairs(rows)
            for C in W.upsets(rows, up):
                if C == 0:
                    continue
                D = ((1 << n) - 1) ^ C
                sig, mu = W.sigma_vector(rows, C, idl, e)
                if any(W.in_band(f) for f in sig.values()):
                    continue
                st['win'] += 1
                elD = [i for i in range(n) if D >> i & 1]
                ant = [(a, b) for ii, a in enumerate(elD) for b in elD[ii + 1:]
                       if (a, b) not in rel and (b, a) not in rel]
                if not ant:
                    continue
                st['anti'] += 1
                quant = all(f in GRID for f in sig.values())
                if quant:
                    st['sigquant'] += 1
                Q = W.insert_below(rows, C)
                E, N = W.pair_counts_scatter(Q)
                abgrid = all(Fraction(N[a][b], E) in GRID for (a, b) in ant)
                if quant and abgrid:
                    st['sigquant_abgrid'] += 1
                    print("   !! SIG-QUANTIZED + AB-ON-GRID (should be impossible):",
                          n, rows, C, {k: str(v) for k, v in sig.items()},
                          [(a, b, str(Fraction(N[a][b], E))) for (a, b) in ant])
                # L1 pure mixture statement, UNCONDITIONAL (no grid, no band):
                #   lam_Q(a,b) >= 2/3  =>  sigma(b) > 2/3 ;  lam_Q(a,b) <= 1/3 => sigma(a) > 2/3
                st.setdefault('L1up', 0)
                st.setdefault('L1dn', 0)
                st.setdefault('L1purefail', 0)
                for (a, b) in ant:
                    v = Fraction(N[a][b], E)
                    if v in GRID:
                        st['L1_ab'] += 1
                        if not max(sig[a], sig[b]) > Fraction(2, 3):
                            print("   !! L1 CORE FAIL", n, rows, C, a, b, v)
                    if v >= Fraction(2, 3):
                        st['L1up'] += 1
                        if not sig[b] > Fraction(2, 3):
                            st['L1purefail'] += 1
                            print("   !! L1-UP FAIL", n, rows, C, a, b, v, sig[b])
                    if v <= Fraction(1, 3):
                        st['L1dn'] += 1
                        if not sig[a] > Fraction(2, 3):
                            st['L1purefail'] += 1
                            print("   !! L1-DN FAIL", n, rows, C, a, b, v, sig[a])
    print("F4b star-clean windows %d ; with D-antichain %d ; sigma-quantized %d ;"
          " quantized AND (a,b) on grid %d (must be 0) ; (a,b)-grid instances %d"
          % (st['win'], st['anti'], st['sigquant'], st['sigquant_abgrid'], st['L1_ab']))
    print("F4c L1 pure statement: up-exit instances %d, down-exit instances %d, failures %d"
          % (st['L1up'], st['L1dn'], st['L1purefail']))
    print("t=%.1f" % (time.time() - t0))


NAMED = [
    ("SEED1  (3,3,2,1)   ", (0, 5, 1, 1), 0b111),
    ("CC9-A  (224,84,24,4)", (0, 0, 209, 34, 65, 2, 0, 65), 0b101010),
    ("CC9-B  (224,84,24,4)", (0, 0, 337, 34, 65, 2, 0, 383, 65), 0b101010),
    ("CC10-A seed*1680   ", (720, 720, 640, 128, 640, 128, 656, 0, 128, 128), 0b1010010000),
    ("CC10-B seed*5040   ", (592, 592, 512, 512, 512, 512, 528, 592, 528, 0), 0b1001010000),
]


def named_face():
    print("\n=== F5 named desk-10 instances (my own code) ===")
    for name, rows, Dmask in NAMED:
        n = len(rows)
        full = (1 << n) - 1
        C = full ^ Dmask
        idl, isid, e, up = W.masks_tables(rows)
        sig, mu = W.sigma_vector(rows, C, idl, e)
        Q = W.insert_below(rows, C)
        E, N = W.pair_counts_scatter(Q)
        rel = W.rel_pairs(rows)
        # m-sequence along the chain D
        elD = sorted(i for i in range(n) if Dmask >> i & 1)
        # order D as chain
        chain = []
        rem = set(elD)
        while rem:
            m = [x for x in rem if not any((rows[x] >> y & 1) for y in rem if y != x)]
            assert len(m) == 1
            chain.append(m[0])
            rem.discard(m[0])
        mseq = []
        for j in range(len(chain) + 1):
            I = set(chain[:j])
            mask = 0
            for x in I:
                mask |= 1 << x
            R = full ^ mask
            mseq.append(W.pair_counts_scatter(W.strip(rows, I) if I else rows)[0] if False else None)
        # direct: inc_r = e(P \ I_r)
        inc = []
        for j in range(len(chain) + 1):
            keep = [i for i in range(n) if i not in set(chain[:j])]
            idx = {i: k for k, i in enumerate(keep)}
            sub = tuple(sum((1 << idx[jj]) for jj in keep if rows[i] >> jj & 1) for i in keep)
            inc.append(W.pair_counts_scatter(sub)[0])
        bandpairs = []
        for x in range(n + 1):
            for y in range(x + 1, n + 1):
                if (x, y) in W.rel_pairs(Q) or (y, x) in W.rel_pairs(Q):
                    continue
                f = Fraction(N[x][y], E)
                if W.in_band(f):
                    bandpairs.append(((x, y), str(f)))
        pairQ = {}
        relQ = W.rel_pairs(Q)
        tw = 0
        for x in range(n + 1):
            for y in range(x + 1, n + 1):
                if (x, y) in relQ or (y, x) in relQ:
                    continue
                f = Fraction(N[x][y], E)
                if f in GRID:
                    pass
                else:
                    pairQ[(x, y)] = str(f)
                if f == Fraction(1, 2):
                    tw += 1
        print("%s  n=%d  e(P)=%d  inc=%s  mu=%d  e(Q)=%d  sigma=%s"
              % (name, n, inc[0], inc, mu, E, {k: str(v) for k, v in sig.items()}))
        print("      off-grid Q-pairs %s ; band pairs %s ; lam=1/2 pairs %d ; tower(Q)=%s"
              % (pairQ, bandpairs, tw, W.is_tower(Q)))


if __name__ == "__main__":
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    core_face(PMAX)
    named_face()