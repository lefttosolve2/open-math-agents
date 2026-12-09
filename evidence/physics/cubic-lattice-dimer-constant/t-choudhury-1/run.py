"""Certified lower bound for the simple cubic dimer entropy (Python 3.12 stdlib)."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from json import dumps
from math import isqrt

ORIGIN = (0, 0, 0)
TARGET = (1, 0, 0)
N = 32768
UNIT = 10**12
S = 6*N*UNIT
INTERVAL = ["0.4450749", "0.4576"]


def need(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


@cache
def neighbors(v):
    return frozenset(v[:i]+(v[i]+s,)+v[i+1:] for i in range(3)
                     for s in (-1, 1))


def cycle_sets(length):
    """Return the anchored vertex sets, weighted by their distinct paths."""
    def walk(last, unseen_steps, used):
        if unseen_steps == 1:
            if TARGET in neighbors(last):
                yield tuple(sorted(used | {TARGET}))
            return
        for w in sorted(neighbors(last) - used - {TARGET}):
            if sum(abs(a-b) for a,b in zip(w,TARGET)) < unseen_steps:
                yield from walk(w, unseen_steps-1, used | {w})
    return Counter(walk(ORIGIN, length-1, frozenset({ORIGIN})))


def block(sites):
    """R: filled two-row rectangle. C: cube, possibly minus an edge."""
    bounds = [(min(v), max(v)) for v in zip(*sites)]
    dim = sorted(end-start+1 for start,end in bounds)
    if dim == [1,2,len(sites)//2]:
        return "R"
    if dim == [2,2,2]:
        miss = sorted(set(product(*(range(a,b+1) for a,b in bounds)))-set(sites))
        if not miss or (len(miss) == 2 and miss[1] in neighbors(miss[0])):
            return "C"
    return None


def edge_profile(x, y, used):
    """One- and two-competitor choices, recording all exact residual degrees."""
    A = neighbors(x) - used - {y}
    B = neighbors(y) - used - {x}
    need(not (A & B), "competitor parity")
    forbidden = used | {x,y}
    deg = {v:len(neighbors(v)-forbidden) for v in A | B}
    singles = Counter(deg.values())
    pairs = Counter((*sorted((deg[v],deg[w])), int(w in neighbors(v)))
                    for v in A for w in B)
    need(all(0<=i<=5 for i in singles), "competitor degree")
    need(all(m<=j<=k<=5 for j,k,m in pairs), "joint competitor degree")
    return tuple(sorted(singles.items())), tuple(sorted(pairs.items()))


def ceildiv(n, d):
    return (n+d-1)//d


def weights(profile, u):
    singles, pairs = profile
    h = sum(count*u[i] for i,count in singles)
    j = sum(count*ceildiv(min(u[a]*u[b-m],u[b]*u[a-m]),S)
            for (a,b,m),count in pairs)
    return h,j


def one_edge(n, d, h, j):
    """Floor S times t/(1+(1+h/S)*t+(j/S)*t^2) at t=n/d."""
    return S*S*n*d // (S*d*d+(S+h)*n*d+j*n*n)


def monomer_caps(n, d):
    return tuple(ceildiv(S*(d+5*n),d+(5+i)*n) for i in range(6))


@cache
def witness_score(profile, activity):
    n,d = activity
    return one_edge(n,d,*weights(profile,monomer_caps(n,d)))


def witnesses(sites):
    """Generate explicit matchable block-plus-edge certificates by subset DP.

    A few activity samples choose which witnesses to keep; choosing any of them
    is sound, and every one is evaluated with rigorous cellwise bounds later.
    """
    size = len(sites)
    masks = {v:1<<i for i,v in enumerate(sites)}
    edges = [(masks[x] | masks[y],x,y) for x,y in combinations(sites,2)
             if y in neighbors(x)]
    complete = (1<<size)-1
    activities = ((7,20),(2,1),(18,1))
    states = defaultdict(list)
    for m,x,y in edges:
        states[m].append(("q", (), (1,1,1)))
    for k in (4,8):
        for subset in combinations(sites,k):
            kind = block(subset)
            if k == 4 and kind == "R":
                kind = "a"
            if kind:
                states[sum(masks[v] for v in subset)].append((kind,(),(1,1,1)))
    for visited in range(1,complete+1):
        if visited not in states:
            continue
        best = {}
        for seed,path,score in states[visited]:
            for i,num in enumerate(score):
                key = (seed,i)
                if key not in best or num > best[key][1][i]:
                    best[key] = (path,score)
        paths = {(seed,path):score for (seed,i),(path,score) in best.items()}
        if visited == complete:
            if size == 6 and (kind:=block(sites)):
                paths[(kind,())] = (1,1,1)
            return tuple(sorted({(seed,tuple(sorted(path))) for seed,path in paths}))
        used = frozenset(v for v in sites if visited & masks[v])
        for em,x,y in edges:
            if visited & em:
                continue
            pf = edge_profile(x,y,used)
            step = tuple(witness_score(pf,t) for t in activities)
            for (seed,path),score in paths.items():
                states[visited | em].append((seed,path+(pf,),
                    tuple(a*b for a,b in zip(score,step))))
    raise ArithmeticError("No cycle matching")


def geometry():
    groups = Counter()
    for length,total,unique in ((4,4,4),(6,44,44),(8,552,540)):
        cycles = cycle_sets(length)
        need(sum(cycles.values()) == total and len(cycles) == unique,
             "cycle enumeration")
        for sites,multiplicity in sorted(cycles.items()):
            groups[witnesses(sites)] += multiplicity
    need(sum(groups.values()) == 600,"geometry covers all anchored paths")
    pfs = set(p for g in groups for _,path in g for p in path)
    pfs = {p:i for i,p in enumerate(sorted(pfs))}
    compiled = [(count,tuple((seed,tuple(pfs[p] for p in path)) for seed,path in g))
                for g,count in sorted(groups.items())]
    return tuple(pfs), compiled


def absence(n,d,k):
    """Exact lower bound on absence, at the upper endpoint t=n/d."""
    v,w = d+5*n,d+(5+k)*n
    return d*w*w, d*w*w+n*v*v


def cell(i, profiles, groups):
    q = i*UNIT
    qp = q+UNIT
    Qhi = qp*(S-qp)
    c = S-2*q
    a = 2*q*q // (c+isqrt(c*c+4*q*q)+1)
    need(0 <= a <= q,"plaquette consistency")
    upper_n,upper_d = Qhi-4*a*a,(S-6*qp)**2
    t0 = S*q//(S-6*q)
    t = t0
    for _ in range(5):
        v,w = S+5*t,S+9*t
        den = S*w+5*t*v
        t = t0*(den+5*t*w)//den
    need(t*upper_d <= S*upper_n,"activity interval")
    if upper_d:
        f,g = absence(upper_n,upper_d,4)
        k,l = absence(upper_n,upper_d,5)
        subtract = (q-a)*k*(f+g)//(g*l)
        caps = monomer_caps(t,S)
        values = []
        for pf in profiles:
            h,j = weights(pf,caps)
            values.append(min(one_edge(t,S,h,j),one_edge(upper_n,upper_d,h,j)))
    else:
        subtract = 0
        values = (0,)*len(profiles)
    need(c+a > subtract,"positive reflection support bound")
    seed = {"q":q, "a":a, "R":a*a//(c+a), "C":a*a//(c+a-subtract)}
    r = 0
    for mult,witnesses in groups:
        best = 0
        for tag,steps in witnesses:
            v = seed[tag]
            for s in steps:
                v = v*values[s]//S
            best = max(best,v)
        r += mult*best*best
    x = S*r//Qhi
    need(0 <= x < S,"log argument")
    value,power = 0,x
    for k in range(1,9):
        value += power//k
        power = power*x//S
    return value


def verify():
    profiles, groups = geometry()
    subtotal = sum(cell(i,profiles,groups) for i in range(N))
    power = S*1829//4421
    base = 0
    for j in range(1,64,2):
        base += power//j
        power = power*1829**2//4421**2
    n,d = 2*N*base+subtotal,2*N*S
    if n * 10**7 < d * 4450749:
        raise ArithmeticError("Computed lower bound falls below the claim")
    return n,d,subtotal,len(profiles),len(groups)


if __name__ == "__main__":
    verify()
    print(dumps({"interval":INTERVAL}))
