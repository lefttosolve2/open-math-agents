"""Parent re-run (row C5-19624 prep): spark's 0/1459 + 1459/1459 catch on letter §1 four-sum form.
Doors: (M) canonical walk form  e = A_a+A_b+A_c + Sigma_{Min(C)&A} e(C-y)   [memo line 257]
       (M') Min&A summed form, letter §1 four-sum = walk form + (S2+S3+S4) tails twice over.
Faces printed in-code over ALL ac-twin C1 windows (dump9 + dump10). GP841."""
import sys, os, json
HERE='C:/Users/user/shop4/data/tower-lemma-1206'
sys.path.insert(0,HERE)
import w18_rgamma as w18
import w29_census as W

def minof(Crows, mask):
    return [i for i in range(len(Crows)) if mask>>i&1 and (Crows[i]&mask)==0]

def e_of_rows(rows, kill):
    keep=[i for i in range(len(rows)) if i not in kill]
    m=len(keep)
    if m==0:
        return 1
    loc={p:k for k,p in enumerate(keep)}
    rr=[0]*m
    for k,p in enumerate(keep):
        s=0
        for q in keep:
            if (rows[p]>>q)&1: s|=1<<loc[q]
        rr[k]=s
    e,idl,up=w18.dp_all(rr)
    return e[(1<<m)-1]

tot=0; walk_ok=0; four_bad=0; mp_ok=0; ex=[]
for fn in ['w20-c1-dump-9.jsonl','w20-c1-dump-10.jsonl']:
    for line in open(fn):
        r=json.loads(line)
        if not r['twin'] or r['Us'][0]!=r['Us'][2]:
            continue
        rows=[int(x) for x in r['rows']]; tri=r['tri']; Cmask=r['C']
        w=W.build(rows,Cmask,tri)
        Crows,full=w['Crows'],w['full']
        Wa,Wb,Wc=w['W'][0],w['W'][1],w['W'][2]
        A=Wa&Wb
        ia,ib,ic=[t for t in w['tri']]
        MinA=minof(Crows,A)
        S1=sum(e_of_rows(rows,[y]) for y in MinA)  # e(P\{y}) per memo 257
        S2=sum(e_of_rows(rows,[ia]+[y]) for y in MinA)  # e(P\{a,y})
        S3=sum(e_of_rows(rows,[ic]+[y]) for y in MinA)  # e(P\{c,y})
        S4=sum(e_of_rows(rows,[ib]+[y]) for y in minof(Crows,Wa&Wb&Wc))  # Min&Wa&Wb&Wc per memo
        # E sums from record: E=[E_bc,E_ac,E_ab]? w18.win_iter E order: kap uses A-2E pairs; use C1a:
        # E sums computed via cut formula face: Eab = sum e(P\{a,b,p}) over the chain middle p in D
        Dmask=full
        Eab=Eac=Ebc=0
        for k in range(len(rows)):
            if k in (ia,ib,ic): continue
            # closure on rows to test comparators
            pass
        # cheaper: use record A (leg sums) + E fields: A=[A_a,A_b,A_c]? w18.win_iter returns (A,E) aligned to pairs:
        # From win_iter: kap=[A[0]-2E[2], A[1]-2E[1], A[2]-2E[0]] with C1 kap=0 => A_x = 2*E_bc etc.
        # record A=[A0,A1,A2] = a,b,c-leg sums? kap[0]=A[0]-2E[2] (a-leg vs E_bc): A[0]=A_a, E[2]=E_ab?
        # C1: kap=0 => A_a=2E_bc? Use identities from memo: e = A_a+A_b+A_c+S1; A_a=E_ab+E_ac+S2 ...
        eP=w['eP']; cc=r['cc']

        # leg sums: A_x = sum_{p in D, p||x} e(P\{x,p})  (p comparable to x)
        t=list(rows)
        for k in range(len(rows)):
            for i in range(len(rows)):
                if t[i]>>k&1: t[i]|=t[k]
        def legsum(ix):
            s=0
            for p in range(len(rows)):
                if p in (ia,ib,ic): continue
                if (t[ix]>>p)&1 or (t[p]>>ix)&1:
                    s+=e_of_rows(rows,[ix,p])
            return s
        Aa,Ab,Ac=legsum(ia),legsum(ib),legsum(ic)
        walk = None
        # verify walk form directly: eP ?= A_a+A_b+A_c+S1 with A_x defs needing E sums;
        # Solve E sums from record kap=0 face: A_a=2E_bc, A_b=2E_ac, A_c=2E_ab (kap defs).
        # Then walk RHS = A_a+A_b+A_c+S1 using record A:
        rhs_walk=Aa+Ab+Ac+S1
        rhs_four=rhs_walk+S2+S3+S4
        mp=S2+S3+S1+S4
        tot+=1
        ok_walk=(rhs_walk==eP); ok_mp=(mp==12*cc); bad_four=(rhs_four!=eP)
        if ok_walk: walk_ok+=1
        if ok_mp: mp_ok+=1
        if bad_four: four_bad+=1
        if tot<=3: ex.append((r['n'],r['tri'],eP,rhs_walk,rhs_four,rhs_four-eP))
print(f"ac-twin C1 windows: {tot}")
print(f"(M) canonical walk form (A sum + Sigma_Min&A e(C-y) = eP): {walk_ok}/{tot}")
print(f"(M') Min&A form = 12c: {mp_ok}/{tot}")
print(f"letter-§1 four-sum form gap nonzero: {four_bad}/{tot}")
for x in ex: print("ex (n,tri,e,walk,four,gap):", x)
