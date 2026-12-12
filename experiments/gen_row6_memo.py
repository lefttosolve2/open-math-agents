"""Memoised variant of the archive gen_row6.py search.

Identical deterministic search, with gen() memoised on the full state
(tuple(rts), c, n, d, L).  Subtree objects are shared (emit_split's
id-based sharing in the original handles this).  Usage:
python3 gen_row6_memo.py z e A cap  (writes row6cert_{z}_{e}.txt, prints stats)
"""
import math
import sys
from pathlib import Path

sys.path.insert(0, "/private/var/folders/fw/pgrtw1f9695djd1hvdsjjrj40000gn/T/opencode/hargrave/v6/lean")
sys.setrecursionlimit(1000000)
_argv = sys.argv
sys.argv = sys.argv[:1]
from gen_cert import mr, small_factor, sublists, log2  # noqa: E402
sys.argv = _argv


def run(z, e, gn, gd, cap=10**7):
    stats = {'up': 0, 'tail': 0, 'adv': 0, 'take': 0, 'maxL': 0, 'hits': 0}
    ze1 = z**e + 1
    obl = []
    t = ze1
    while t % 2 == 0:
        t //= 2
    p = 3
    while t > 1:
        if t % p == 0:
            obl.append(p)
            while t % p == 0:
                t //= p
        p += 2
    stats['obl'] = obl

    def tail_ok(rts, c, n, d, L):
        if L < 4:
            return False
        P = 2**(log2(L)+1)
        Tn = P
        Td = P - 4
        for r in rts:
            a = max(L, 2*r-1)
            Tn *= a+1
            Td *= a-1
        Tn *= (L+1)**c
        Td *= (L-1)**c
        return n*Tn*gd <= (2*gd - gn)*d*Td

    def cands(rts, c, L, Lp):
        out = {}
        for S in sublists(rts):
            D = math.prod(S)
            for j in range(c+1):
                Dz = D * z**j
                for b in range(0, log2(Lp)+2):
                    y = 2**b*Dz - 1
                    if y >= Lp:
                        break
                    if L <= y and y != z and y not in out:
                        out[y] = (S, j, b)
        return out

    cnt = [0]
    memo = {}

    def gen(rts, c, n, d, L):
        key = (tuple(rts), c, n, d, L)
        if key in memo:
            stats['hits'] += 1
            return memo[key]
        cnt[0] += 1
        if cnt[0] % 500000 == 0:
            print(f"calls={cnt[0]} hits={stats['hits']} memo={len(memo)} "
                  f"maxL={stats['maxL']}", flush=True)
        if cnt[0] > cap:
            raise RuntimeError("cap")
        stats['maxL'] = max(stats['maxL'], L)
        for o in obl:
            if o < L and d % o != 0:
                stats['dead'] = stats.get('dead', 0) + 1
                res = ('obl', o)
                memo[key] = res
                return res
        if n > 2*d:
            stats['up'] += 1
            res = ('up',)
            memo[key] = res
            return res
        pending = any(o >= L for o in obl)
        assert pending or (2*d - n)*gd >= gn*d, ("gap violated", rts, c, n, d)
        if tail_ok(rts, c, n, d, L):
            stats['tail'] += 1
            res = ('tail',)
            memo[key] = res
            return res
        Lp = 2*L
        cs = cands(rts, c, L, Lp)
        plan = []
        ws = set()
        for y in sorted(cs):
            if mr(y):
                plan.append((y, sorted(ws)))
                ws = set()
            else:
                ws.add(small_factor(y))

        def build(i, lastws):
            if i == len(plan):
                t = gen(rts, c, n, d, Lp)
                stats['adv'] += 1
                return ('adv', Lp, lastws, t)
            y, w = plan[i]
            S, j, b = cs[y]
            nr = [r for r in rts if r not in S] + ([] if ze1 % y == 0 else [y])
            t1 = gen(nr, c-j, n*(y+1), d*y, y+1)
            t2 = build(i+1, lastws)
            stats['take'] += 1
            node = ('take', S, j, b, t1, t2)
            stats['adv'] += 1
            return ('adv', y, w, node)

        res = build(0, sorted(ws))
        memo[key] = res
        return res

    cert = gen([], e, ze1, z**e, 3)
    return cert, stats, cnt[0]


def size(c, seen=None):
    return 1 + sum(size(x) for x in c[1:] if isinstance(x, tuple))


def lean(c):
    k = c[0]
    if k == 'up':
        return '.U'
    if k == 'tail':
        return '.T'
    if k == 'obl':
        return f'(.O {c[1]})'
    if k == 'adv':
        return f"(.A {c[1]} [{','.join(map(str, c[2]))}] {lean(c[3])})"
    return f"(.K [{','.join(map(str, c[1]))}] {c[2]} {c[3]} {lean(c[4])} {lean(c[5])})"


if __name__ == "__main__":
    z, e, A = map(int, sys.argv[1:4])
    cap = int(sys.argv[4]) if len(sys.argv) > 4 else 10**6
    # reuse archive mirror checker
    import gen_row6 as G
    try:
        cert, stats, nodes = run(z, e, 1, 2**A, cap)
        print(z, e, A, "gen_calls", nodes, "tree_size", size(cert), stats,
              "maxL 2^%.1f" % math.log2(stats['maxL']),
              "mirror", G.mirror(z, e, 2**A, cert), flush=True)
        Path(f"row6cert_{z}_{e}.memo.txt").write_text(lean(cert))
    except Exception as ex:
        print(z, e, A, "FAIL", ex, flush=True)
