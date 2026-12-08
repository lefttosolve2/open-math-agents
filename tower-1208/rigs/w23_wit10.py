import sys, os, itertools
sys.stdout.reconfigure(errors="replace")
from fractions import Fraction
sys.path.insert(0, os.path.expanduser("C:/Users/user/shop4/data/tower-lemma-1206"))
import w18_rgamma as R
# PARENT DOOR for census-10 witnesses: for the 4 posets + 8 windows:
#  (1) re-compute C1 face (e = 2E + 12c, kappa equal)
#  (2) enumerate ALL poset automorphisms (all n! perms) -> expect none
#  (3) D-pair balance face: every D-pair at 1/2 via LE(Q) pair counts
WIT = [
 ((240, 176, 208, 96, 0, 0, 0, 0, 767, 246), [(4,5,7),(4,6,7)]),
 ((252, 356, 0, 224, 132, 0, 0, 0, 100, 236), [(2,5,6)]),
 ((636, 100, 0, 608, 580, 0, 0, 548, 742, 0), [(2,6,9),(5,6,9)]),
 ((0, 1013, 577, 1013, 0, 528, 0, 81, 725, 0), [(0,4,6)]),
 ((0, 373, 321, 373, 0, 273, 0, 80, 0, 501), [(0,4,8),(0,6,8)]),
]
def e_mask(rows, n):
    e = [0]*(1<<n); e[0]=1
    for m in range(1,1<<n):
        s=0
        for i in range(n):
            if (m>>i&1) and (rows[i]&m)==0: s+=e[m^(1<<i)]
        e[m]=s
    return e
def automorphisms(rows, n):
    out=[]
    for p in itertools.permutations(range(n)):
        ok=True
        for i in range(n):
            for j in range(n):
                rij = (rows[i]>>j)&1
                rpi = (rows[p[i]]>>p[j])&1
                if rij!=rpi: ok=False;break
            if not ok: break
        if ok: out.append(p)
    return out
def dpair_halves(rows, n, D):
    # Q = P + z, z below C = P\D, z perp D; every D-pair lambda_Q == 1/2?
    N=n+1; z=n
    Dmask=0
    for d in D: Dmask|=1<<d
    rowsQ=[row | (1<<z) if not (Dmask>>v&1) else row for v,row in enumerate(rows)] + [0]
    e=[0]*(1<<N); e[0]=1
    for m in range(1,1<<N):
        s=0
        for i in range(N):
            if (m>>i&1) and (rowsQ[i]&m)==0: s+=e[m^(1<<i)]
        e[m]=s
    mu=e[(1<<N)-1]
    res={}
    full=(1<<N)-1
    for (x,y) in itertools.combinations(D,2):
        cnt=0
        for m in range(1,1<<N):
            if (m>>x&1) and not (m>>y&1):
                comp=full^m
                ideal=all((rowsQ[i]&m)==rowsQ[i] for i in range(N) if m>>i&1)
                if not ideal: continue
                if (rowsQ[y]&comp)!=0: continue
                cnt+=e[m]*e[comp^(1<<y)]
        res[(x,y)]=Fraction(cnt,mu)
    return mu,res
for rows, tris in WIT:
    n=len(rows); full=(1<<n)-1
    e=e_mask(rows,n); eP=e[full]
    autos=automorphisms(rows,n)
    nonident=[p for p in autos if any(p[i]!=i for i in range(n))]
    print("POSET", rows, "-> automorphisms:", len(autos), "non-identity:", len(nonident))
    for D in tris:
        Dmask=0
        for x in D: Dmask|=1<<x
        Cmask=full^Dmask
        A={x:e[full^(1<<x)] for x in D}
        Esum=e[full^((1<<D[1])|(1<<D[2]))]+e[full^((1<<D[0])|(1<<D[2]))]+e[full^((1<<D[0])|(1<<D[1]))]
        c=e[Cmask]
        eq = (eP==2*Esum+12*c)
        a,b,cc=D
        kd=(A[a]-2*e[full^((1<<b)|(1<<cc))], A[b]-2*e[full^((1<<a)|(1<<cc))], A[cc]-2*e[full^((1<<a)|(1<<b))])
        mu,res=dpair_halves(rows,n,D)
        allhalf=all(v==Fraction(1,2) for v in res.values())
        print("  D=",D,"C1: e-eq",eq,"kappa",kd,"equal",kd[0]==kd[1]==kd[2],"| mu",mu,"all D-pairs 1/2:",allhalf, dict(res))
