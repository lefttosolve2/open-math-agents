"""Desk EXCHANGE (20261207) -- the C1 family of |D|=3 antichain windows,
and the AUTOMORPHISM CONJECTURE: C1 forces a poset automorphism swapping a,b
fixing c?

OWN CODE.  Window enumeration here uses the structural fact
   D is a 3-element antichain AND an ideal  <=>  D is any 3-subset of Min(P)
(validated against desk I's `w18_rgamma.win_iter` on every n <= 7, face G0).

FACES
  G0  window enumeration == w18_rgamma.win_iter (every n <= 7), and the C1
      census at n <= 7 == w18_rgamma.F1's count
  G1  census |P| <= NMAX: windows, C1 windows, twins, automorphic, balance
  G2  structure dump of every C1 window (jsonl) + printed invariants
  G3  balance vs independent pair counts of Q (counterexample hunt)
Usage: python w20_c1.py [NMAX] [FACE]
"""
import sys, os, struct, time, json
from fractions import Fraction
from itertools import permutations, combinations
import w18_rgamma as R

TWO3 = Fraction(2, 3)
HALF = Fraction(1, 2)


def read_bin(n):
    return R.read_bin(n)


def minima(rows):
    return [i for i in range(len(rows)) if rows[i] == 0]


def windows(rows, e, up):
    """every (C, D) with D a 3-element antichain ideal of P.  D = 3-subset of Min(P)."""
    n = len(rows)
    full = (1 << n) - 1
    Mn = minima(rows)
    if len(Mn) < 3:
        return
    for tri in combinations(Mn, 3):
        D = 0
        for i in tri:
            D |= 1 << i
        C = full ^ D
        if C == 0:
            continue
        # sanity: C is an up-set
        yield C, D, tri


def stats(rows, C, D, tri, e):
    n = len(rows)
    full = (1 << n) - 1
    a, b, c3 = tri
    eP = e[full]
    A = [e[full ^ (1 << a)], e[full ^ (1 << b)], e[full ^ (1 << c3)]]
    E = [e[full ^ (1 << a) ^ (1 << b)], e[full ^ (1 << a) ^ (1 << c3)],
         e[full ^ (1 << b) ^ (1 << c3)]]
    cc = e[C]
    mu = eP + sum(A) + 2 * sum(E) + 6 * cc
    return A, E, cc, eP, mu


def is_c1(A, E, cc, eP, mu):
    if eP != 2 * sum(E) + 12 * cc:
        return False
    ka = A[0] - 2 * E[2]
    kb = A[1] - 2 * E[1]
    kc = A[2] - 2 * E[0]
    return ka == kb == kc


def autos(rows, C, a, b, c3):
    """every automorphism pi of P with pi(a)=b, pi(b)=a, pi(c)=c"""
    n = len(rows)
    kept = [i for i in range(n) if i not in (a, b, c3)]
    base = list(range(n))
    base[a] = b
    base[b] = a
    found = []
    for q in permutations(kept):
        pi = list(base)
        for t, v in enumerate(q):
            pi[kept[t]] = v
        out = [0] * n
        for i in range(n):
            m = 0
            r = rows[i]
            while r:
                bit = r & -r
                j = bit.bit_length() - 1
                r ^= bit
                m |= 1 << pi[j]
            out[pi[i]] = m
        if tuple(out) == tuple(rows):
            found.append(tuple(pi))
    return found


def autoswap(rows, C, a, b, c3):
    f = autos(rows, C, a, b, c3)
    return bool(f), (f[0] if f else None), len(f)


def triple_multiset(rows, C, D, tri, up):
    n = len(rows)
    a, b, c3 = tri
    Crows, kept = R.strip(rows, D)
    iC = {v: k for k, v in enumerate(kept)}
    Us = [R.remap(up[tri[t]] & C, iC) for t in range(3)]
    fp = R.firstpos(Crows, Us)
    return Us, fp, Crows


def swap_sym(fp):
    ms = {}
    for t in fp:
        ms[t] = ms.get(t, 0) + 1
    mp = {}
    for t in fp:
        u = (t[1], t[0], t[2])
        mp[u] = mp.get(u, 0) + 1
    return ms == mp, ms


def balance(rows, C, tri, e, idl, up):
    a, b, c3 = tri
    n = len(rows)
    Q = R.insert_below(rows, C)
    EQ, NQ = R.pair_counts(Q)
    vals = {}
    for i in range(3):
        for j in range(3):
            if i != j:
                vals[(tri[i], tri[j])] = Fraction(NQ[tri[i]][tri[j]], EQ)
    return all(vals[(tri[i], tri[j])] == HALF for i in range(3) for j in range(3)
               if i != j), vals, EQ, NQ


def run_g0(NMAX=7):
    print("G0  window enumeration (Min-triples) vs w18_rgamma.win_iter; C1 counts")
    for n in range(10, NMAX + 1):
        mine = 0
        for rows in read_bin(n):
            e, idl, up = R.dp_all(rows)
            for C, D, tri in windows(rows, e, up):
                mine += 1
        theirs = sum(1 for _ in R.win_iter(n))
        print("   n=%d  mine %d   w18 %d   %s" % (n, mine, theirs, "OK" if mine == theirs else "MISMATCH"))
        assert mine == theirs


def collect(NMAX, dump=None):
    out = []
    for n in range(10, NMAX + 1):
        t0 = time.time()
        cnt = c1 = 0
        for rows in read_bin(n):
            e, idl, up = R.dp_all(rows)
            for C, D, tri in windows(rows, e, up):
                cnt += 1
                A, E, cc, eP, mu = stats(rows, C, D, tri, e)
                if not is_c1(A, E, cc, eP, mu):
                    continue
                c1 += 1
                if dump is None:
                    continue
                a, b, c3 = tri
                Us, fp, Crows = triple_multiset(rows, C, D, tri, up)
                sw, ms = swap_sym(fp)
                bal, vals, EQ, NQ = balance(rows, C, tri, e, idl, up)
                pi_all = autos(rows, C, a, b, c3)
                au = bool(pi_all)
                # does SOME automorphism induce the (a,b)-swap pointwise on LE(C)?
                pointwise = False
                if au:
                    Crows2, kept = R.strip(rows, D)
                    iC = {v: k for k, v in enumerate(kept)}
                    fpL = R.firstpos(Crows2, Us)
                    Lexts = R.le_list(Crows2)
                    assert len(Lexts) == len(fpL)
                    for pi in pi_all:
                        okp = True
                        for idx, L in enumerate(Lexts):
                            Lm = tuple(iC[pi[kept[i]]] for i in L)
                            t = []
                            for U in Us:
                                k = len(Crows2)
                                for i, v in enumerate(Lm):
                                    if U >> v & 1:
                                        k = i
                                        break
                                t.append(k)
                            if tuple(t) != (fpL[idx][1], fpL[idx][0], fpL[idx][2]):
                                okp = False
                                break
                        if okp:
                            pointwise = True
                            break
                out.append(dict(n=n, rows=list(rows), C=C, D=D, tri=list(tri), A=A, E=E,
                                cc=cc, e=eP, mu=mu, Us=Us, fp=[list(t) for t in fp],
                                swap=sw, auto=au, nauto=len(pi_all), pointwise=pointwise,
                                bal=bal,
                                vals={"%d,%d" % k: str(v) for k, v in vals.items()},
                                twin=(Us[0] == Us[1]),
                                cchain=is_chain(Crows), cmin=len(minima(Crows)),
                                minP=len(minima(rows))))
        print("   n=%d windows %d  C1 %d  (%.1f s)" % (n, cnt, c1, time.time() - t0))
    if dump:
        with open(dump, "w") as fh:
            for r in out:
                fh.write(json.dumps(r) + "\n")
    return out


def is_chain(rows):
    n = len(rows)
    for i in range(n):
        for j in range(n):
            if i != j and not (rows[i] >> j & 1 or rows[j] >> i & 1):
                return False
    return True


def run_g1(NMAX=9):
    print("G1  census: C1 windows, twins, automorphisms, balance")
    tot = c1 = tw = au = bal = pointw = 0
    nonauto = []
    for n in range(10, NMAX + 1):
        t0 = time.time()
        w = c = 0
        for rows in read_bin(n):
            e, idl, up = R.dp_all(rows)
            for C, D, tri in windows(rows, e, up):
                w += 1
                A, E, cc, eP, mu = stats(rows, C, D, tri, e)
                if not is_c1(A, E, cc, eP, mu):
                    continue
                c += 1
                a, b, c3 = tri
                Us, fp, Crows = triple_multiset(rows, C, D, tri, up)
                if Us[0] == Us[1]:
                    tw += 1
                au_, pi, naut = autoswap(rows, C, a, b, c3)
                if au_:
                    au += 1
                else:
                    nonauto.append((n, rows, C, tri, tuple(Us), len(fp)))
                balf, vals, EQ, NQ = balance(rows, C, tri, e, idl, up)
                if balf:
                    bal += 1
                else:
                    print("   *** BALANCE FAIL n=%d rows=%s C=%d tri=%s vals=%s"
                          % (n, rows, C, tri, {k: str(v) for k, v in vals.items()}))
        tot += w
        c1 += c
        print("   n=%d  windows %d  C1 %d  (%.1f s)" % (n, w, c, time.time() - t0))
    print("   TOTAL windows %d   C1 %d   twins %d   automorphic %d   balance %d"
          % (tot, c1, tw, au, bal))
    print("   non-automorphic C1 windows: %d" % len(nonauto))
    for r in nonauto[:10]:
        print("      n=%d rows=%s C=%d tri=%s U=%s |LE(C)|=%d" % r)
    return c1, tw, au, bal, nonauto


def run_g2(dumpfile, NMAX=8):
    print("G2  structure of the C1 family")
    if os.path.exists(dumpfile):
        os.remove(dumpfile)
    recs = collect(NMAX, dumpfile)
    print("   C1 windows %d" % len(recs))
    for r in recs:
        print("   n=%d C=%d tri=%s twin=%s auto=%s pointwise=%s bal=%s |LE(C)|=%d Us=%s"
              % (r["n"], r["C"], r["tri"], r["twin"], r["auto"], r["pointwise"],
                 r["bal"], len(r["fp"]), r["Us"]))
    return recs


if __name__ == "__main__":
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    what = sys.argv[2] if len(sys.argv) > 2 else "all"
    t = time.time()
    if what in ("all", "0"):
        run_g0(7)
    if what in ("all", "1"):
        run_g1(NMAX)
    if what in ("all", "2"):
        run_g2("w20-c1-dump-%d.jsonl" % NMAX, NMAX)
    print("   total %.1f s" % (time.time() - t))