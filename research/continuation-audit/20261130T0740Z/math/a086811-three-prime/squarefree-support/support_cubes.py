#!/usr/bin/env python3
"""Exact lcm-support counts and the q-1/q+1 support-cube identities.

This computes fixed support examples, not a new canonical interval.
Partition enumeration and a separate Euler-product Mobius inversion
are compared. Large cube examples use exact inverse periodicity.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from math import isqrt, lcm, prod
from pathlib import Path
import hashlib
import json

HERE=Path(__file__).resolve().parent
OLD_SHA='ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb'
OBSTRUCTION_SHA='7377b3494734c2b86e4c6c4329c6d89532e155e828e665ddd0341cc5df583139'


@cache
def factors(n):
    out=[];p=2
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0:n//=p
        p+=1
    if n>1:out.append(n)
    return tuple(out)


def mu(n):
    ps=factors(n)
    return 0 if any(n%(p*p)==0 for p in ps) else (-1)**len(ps)


def divisors(n):
    assert mu(n)!=0
    out=[1]
    for p in factors(n):out += [d*p for d in out]
    return sorted(out)


def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def D(n):return prod(p+1 for p in factors(n))


def euler_term(u,m):
    return 1 if u==-1 else (-1 if u==1 and m==1 else 0)


def paired(counts):
    L=lcm(*(j for j,m in counts));a=b=1
    for j,m in counts:
        u=mu(L//j)
        a*=euler_term(u,m);b*=euler_term(-u,m)
    return a+b


def partitions(total,parts,index=0):
    if index==len(parts):
        if total==0:yield ()
        return
    j=parts[index]
    for m in range(total//j+1):
        for tail in partitions(total-m*j,parts,index+1):
            yield (((j,m),)+tail) if m else tail


@cache
def euler_coefficient(d,n,sign):
    assert sign in (1,-1) and mu(d)!=0
    if n<0:return 0
    # C_d is a polynomial, while 1/C_d is periodic with period d.
    degree=1 if d==1 else prod(p-1 for p in factors(d))
    if sign==1 and n>degree:return 0
    if sign==-1:n%=d
    if d==1 and sign==-1:return 1
    a=[1]+[0]*n
    for j in divisors(d):
        if j>n:continue
        exponent=sign*mu(d//j)
        if exponent==1:
            for k in range(n,j-1,-1):a[k]-=a[k-j]
        else:
            for k in range(j,n+1):a[k]+=a[k-j]
    return a[n]


def A(d,q):return euler_coefficient(d,q,1)+euler_coefficient(d,q,-1)


def K(L,q):return sum(mu(L//d)*A(d,q) for d in divisors(L))


def support_group_check(q):
    assert prime(q) and q%2
    groups=defaultdict(int);all_count=0
    for counts in partitions(q,tuple(range(1,q+1,2))):
        all_count+=1
        L=lcm(*(j for j,m in counts))
        if mu(L)==0:continue
        T=paired(counts)
        if T:groups[L]+=T
    rows=[]
    for L,value in sorted(groups.items()):
        assert K(L,q)==value
        rows.append({'L':L,'mu_L':mu(L),'K':value,
                     'reduced_support_weight':str(Q(value,6*D(L)))})
    total=sum((Q(r['reduced_support_weight']) for r in rows),Q())
    return {'q':q,'all_odd_partitions_enumerated':all_count,
            'support_rows':rows,'complete_e_q':str(total)}


def negative_even_support():
    q=59;L=1155
    allowed=tuple(d for d in divisors(L) if d<=q)
    counts_by_T=Counter();rows=[];allowed_count=0;support_count=0
    for counts in partitions(q,allowed):
        allowed_count+=1
        if lcm(*(j for j,m in counts))!=L:continue
        support_count+=1;T=paired(counts);counts_by_T[T]+=1
        if T:rows.append({'multiplicities':dict(counts),'T':T})
    assert counts_by_T=={1:45,-1:47,0:259}
    table=[]
    for d in divisors(L):
        direct=euler_coefficient(d,q,1);inverse=euler_coefficient(d,q,-1)
        table.append({'d':d,'C_d_coefficient':direct,'inverse_C_d_coefficient':inverse,
                      'mu_L_over_d':mu(L//d),'contribution_to_K':mu(L//d)*(direct+inverse)})
    assert sum(r['contribution_to_K'] for r in table)==K(L,q)==-2
    return {'q':q,'L':L,'mu_L':mu(L),'allowed_parts':allowed,
            'partitions_using_allowed_parts':allowed_count,
            'partitions_with_exact_L':support_count,
            'positive_T_count':45,'negative_T_count':47,'zero_T_count':259,
            'K':'-2','reduced_support_weight':str(Q(-2,6*D(L))),
            'nonzero_partition_rows':rows,'separate_author_euler_table':table}


def cube(q,P,neighbor):
    assert prime(q) and q%2 and P%2 and mu(P)!=0
    assert neighbor in (-1,1) and (q+neighbor)%P==0
    rows=[]
    for L in divisors(P):
        actual=K(L,q)
        expected=(-2)**len(factors(L)) if neighbor==-1 else mu(L)
        assert actual==expected
        rows.append({'L':L,'K':actual,'reduced_support_weight':str(Q(actual,6*D(L)))})
    formula=Q(1,6)*prod((Q(p-1,p+1) if neighbor==-1 else Q(p,p+1)
                         for p in factors(P)),start=Q(1))
    total=sum((Q(r['reduced_support_weight']) for r in rows),Q())
    assert total==formula>0
    return {'q':q,'P':P,'neighbor':'q-1' if neighbor==-1 else 'q+1',
            'support_rows':rows,'cube_weight':str(total)}


def main():
    old_path=HERE/'../canonical-coefficients/CANONICAL_INTERVAL_512.json'
    assert hashlib.sha256(old_path.read_bytes()).hexdigest()==OLD_SHA
    obstruction=HERE/'../odd-prime-pairing/ODD_PRIME_PAIRING_OBSTRUCTION.md'
    assert hashlib.sha256(obstruction.read_bytes()).hexdigest()==OBSTRUCTION_SHA
    old=json.loads(old_path.read_text());old_rows={r['n']:r for r in old['rows']}
    grouped=[support_group_check(q) for q in (5,37)]
    for case in grouped:assert Q(case['complete_e_q'])==Q(old_rows[case['q']]['e_n'])
    assert grouped[0]['support_rows']==[
        {'L':1,'mu_L':1,'K':1,'reduced_support_weight':'1/6'},
        {'L':3,'mu_L':-1,'K':-1,'reduced_support_weight':'-1/24'}]
    singleton=[]
    for q in (3,5,7,11,13,17,19):
        terms=[]
        for p in range(3,q,2):
            if prime(p):
                value=-1-int((q-1)%p==0)
                assert K(p,q)==value
                terms.append({'p':p,'K':value,'weight':str(Q(value,6*(p+1)))})
        total=Q(1,6)+sum((Q(t['weight']) for t in terms),Q())
        singleton.append({'q':q,'single_prime_supports':terms,'including_L1_total':str(total)})
    assert all(Q(r['including_L1_total'])>0 for r in singleton[:-1])
    assert Q(singleton[-1]['including_L1_total'])==Q(-1,3024)
    cases=((19,3,-1),(19,5,1),(37,3,-1),(37,19,1),(59,29,-1),(59,15,1),
           (211,105,-1),(211,53,1),(2311,1155,-1),(2309,1155,1),
           (120121,15015,-1),(30029,15015,1))
    cubes=[cube(*case) for case in cases]
    unions=[]
    for q in (5,7,19,37,59,211):
        Pminus=prod(p for p in factors(q-1) if p!=2)
        Pplus=prod(p for p in factors(q+1) if p!=2)
        minus=cube(q,Pminus,-1);plus=cube(q,Pplus,1)
        union=Q(minus['cube_weight'])+Q(plus['cube_weight'])-Q(1,6)
        e=Q(old_rows[q]['e_n'])
        unions.append({'q':q,'P_minus':Pminus,'P_plus':Pplus,
                       'minus_cube_weight':minus['cube_weight'],'plus_cube_weight':plus['cube_weight'],
                       'overlap_L1_weight':'1/6','union_weight':str(union),
                       'previously_reviewed_e_q':str(e),'exact_omitted_remainder':str(e-union)})
    result={
        'schema':'a086811-squarefree-support-cubes-v1',
        'status':'EXACT_AUTHOR_CERTIFICATE_NOT_YET_INDEPENDENTLY_REVIEWED',
        'scope':'Exact support counts and positive neighbor cubes at prime degrees; their complement is not proved nonnegative. No new canonical interval or Lean acceptance.',
        'primary_source':'https://arxiv.org/pdf/0803.2483v1, Theorem 5, reduced weights T/(6D(L)).',
        'bound_inputs_sha256':{'../canonical-coefficients/CANONICAL_INTERVAL_512.json':OLD_SHA,
                              '../odd-prime-pairing/ODD_PRIME_PAIRING_OBSTRUCTION.md':OBSTRUCTION_SHA},
        'complete_support_group_examples':grouped,
        'singleton_support_prefixes':singleton,
        'negative_even_support':negative_even_support(),
        'neighbor_cube_examples':cubes,
        'neighbor_cube_unions_and_exact_remainders':unions}
    path=HERE/'SUPPORT_CUBES_CERTIFICATE.json'
    path.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'negative_even_support':{k:v for k,v in result['negative_even_support'].items()
                     if k not in ('nonzero_partition_rows','separate_author_euler_table')},
                      'cube_example_count':len(cubes),'unions':unions},indent=2))


if __name__=='__main__':main()
