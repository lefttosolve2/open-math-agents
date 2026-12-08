"""Parent re-run, clean (row C5-19624 prep). Memo 257 canonical:
 e = A_a+A_b+A_c + Sigma_{Min(C)&A} e(P-y)
 A_a = E_ab+E_ac + Sigma_{Min(C)&(Wb&Wc)} e(P-a-y);  A_b = E_ab+E_bc + Sigma_{Min(C)&W} e(P-b-y)
 A_c = E_bc+E_ac + Sigma_{Min(C)&(Wa&Wb)} e(P-c-y);   C1a: e = 2(E_ab+E_ac+E_bc)+12c
 E_xy = Sigma_{p in D, x<p<y} e(P-p).  Letter §1 four-sum = canonical + (S2+S3+S4) extra.
Faces in-code over all ac-twin C1 windows (dump9+dump10)."""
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
    if m==0: return 1
    loc={p:k for k,p in enumerate(keep)}
    rr=[0]*m
    for k,p in enumerate(keep):
        s=0
        for q in keep:
            if (rows[p]>>q)&1: s|=1<<loc[q]
        rr[k]=s
    e,idl,up=w18.dp_all(rr)
    return e[(1<<m)-1]

tot=0; walk_ok=0; four_gap_nonzero=0; mp_ok=0; c1a_ok=0; ex=[]
for fn in ['w20-c1-dump-9.jsonl','w20-c1-dump-10.jsonl']:
    for line in open(fn):
        r=json.loads(line)
        if not r['twin'] or r['Us'][0]!=r['Us'][2]: continue
        rows=[int(x) for x in r['rows']]; tri=r['tri']
        ia,ib,ic=tri  # build() keeps rows space for tri
        w=W.build(rows,r['C'],tri)
        Crows,full=w['Crows'],w['full']
        Wa,Wb,Wc=w['W'][0],w['W'][1],w['W'][2]
        A=Wa&Wb
        eP=w['eP']; cc=r['cc']
        # closure
        t=list(rows)
        for k in range(len(rows)):
            for i in range(len(rows)):
                if t[i]>>k&1: t[i]|=t[k]
        def E_pair(i,j):  # sum over p: i<p<j of e(P-p)
            s=0
            for p in range(len(rows)):
                if p in (ia,ib,ic): continue
                if (t[p]>>i)&1 and (t[j]>>p)&1: s+=e_of_rows(rows,[p])
            return s
        Eab=E_pair(ia,ib); Ebc=E_pair(ib,ic); Eac=E_pair(ia,ic)
        MinA=minof(Crows,A)
        S1=sum(e_of_rows(rows,[y]) for y in MinA)
        S2=S3=sum(e_of_rows(rows,[ia,y]) for y in MinA) if False else 0,0
        S2=sum(e_of_rows(rows,[ia,y]) for y in MinA)   # Wb&Wc = A at twin
        S3=sum(e_of_rows(rows,[ic,y]) for y in minof(Crows,Wa&Wb))  # Wa&Wb = A
        S4=sum(e_of_rows(rows,[ib,y]) for y in minof(Crows,Wa))     # Min&W (W=Wa=Wc)
        Aa=Eab+Eac+S2; Ac=Ebc+Eac+S3; Ab=Eab+Ebc+S4
        rhs_walk=Aa+Ab+Ac+S1
        rhs_four=rhs_walk+(S2+S3+S4)
        c1a=2*(Eab+Eac+Ebc)+12*cc
        mp=S2+S3+S1+S4
        tot+=1
        if c1a==eP: c1a_ok+=1
        if rhs_walk==eP: walk_ok+=1
        if rhs_four!=eP: four_gap_nonzero+=1
        if mp==12*cc: mp_ok+=1
        if tot<=3: ex.append((r['n'],tuple(tri),eP,rhs_walk,rhs_four,rhs_four-eP,mp,12*cc))
print(f"ac-twin C1 windows: {tot}")
print(f"C1a control e = 2(Eab+Eac+Ebc)+12c: {c1a_ok}/{tot}")
print(f"(M) canonical walk form: {walk_ok}/{tot}")
print(f"letter-1 four-sum gap nonzero: {four_gap_nonzero}/{tot}")
print(f"(M') Min&A form = 12c: {mp_ok}/{tot}")
for x in ex: print("ex (n,tri,e,walk,four,gap,mp,12c):", x)
