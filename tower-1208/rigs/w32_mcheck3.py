"""Parent re-run (row C5-19624): spark's catch on letter §1 four-sum (M) text.
Uses desk Q's OWN machinery (w29_census.recs + w29_q1_twin.eP_del/shape_of) to compute:
 (1) canonical (M) walk form:  e = A_a+A_b+A_c + Sigma_{Min&A} e(P-y)  [memo 257]
     with A_a=Eab+Eac+Sigma_{Min&(Wb&Wc)}e(P-a-y), etc. (memo defs), E via cutsums/dp.
 (2) letter-§1 four-sum: same RHS PLUS tails (S2+S3+S4) — the double-count spark measured.
 (3) (M') control = 12c.  All faces in-code. GP841."""
import sys, os
HERE='C:/Users/user/shop4/data/tower-lemma-1206'
sys.path.insert(0,HERE)
import w18_rgamma as w18
import w29_census as W
from w29_q1_twin import twin_ac, eP_del, shape_of

R = W.recs()
tot=walk_ok=four_bad=four_pass=mp_ok=0
gap_ex=[]
for r in R:
    if not twin_ac(r): continue
    earr,idl,up = w18.dp_all(r["rows"])
    r["earr"]=earr
    s=shape_of(r)
    Wa,Wb,Wc=r["W"]
    mc=s["mc"]
    # tails per memo defs
    S1=sum(eP_del(r,earr,[y],[]) for y in s["inA"])                       # Sigma_{Min&A} e(P-y)
    S2=sum(eP_del(r,earr,[y],[0]) for y in s["inA"])                     # Sigma_{Min&(Wb&Wc)=A} e(P-a-y)
    S3=sum(eP_del(r,earr,[y],[2]) for y in s["inA"])                     # Sigma_{Min&(Wa&Wb)=A} e(P-c-y)
    S4=sum(eP_del(r,earr,[y],[1]) for y in [y for y in mc if Wa>>y&1])   # Sigma_{Min&W} e(P-b-y)
    # record fields: A = [e(P-a),e(P-b),e(P-c)], E = [e(P-a-b),e(P-a-c),e(P-b-c)] (w18.masses3)
    rr=r
    eP=rr["eP"]; cE=rr.get("A"); eE=rr.get("E")
    # C1a via record: e = 2*sum(E)+12c ?
    c1a=2*sum(eE)+12*rr["cc"]
    # leg sums memo 257 defs, tails via desk Q eP_del:
    Aa=Eab+Eac+S2; Ac=Ebc+Eac+S3; Ab=Eab+Ebc+S4
    cc=r["cc"]
    rhs_walk=Aa+Ab+Ac+S1
    rhs_four=rhs_walk+(S2+S3+S4)
    mp=S1+S2+S3+S4
    tot+=1
    if rhs_walk==eP: walk_ok+=1
    if rhs_four!=eP: four_bad+=1
    else: four_pass+=1
    if mp==12*cc: mp_ok+=1
    if tot<=4: gap_ex.append((r.get("C"),eP,rhs_walk,rhs_four,rhs_four-eP))
print(f"ac-twin C1 windows: {tot}")
print(f"(M) canonical walk form: {walk_ok}/{tot}")
print(f"letter-1 four-sum gap NONZERO: {four_bad}/{tot}   (passes {four_pass})")
print(f"(M') = 12c: {mp_ok}/{tot}")
for x in gap_ex: print("ex (C,e,walk,four,gap):", x)
