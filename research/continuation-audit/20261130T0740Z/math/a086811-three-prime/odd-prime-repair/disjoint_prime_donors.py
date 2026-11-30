#!/usr/bin/env python3
"""Exact examples for the uniform, disjoint residual-seven repair lemma.

No canonical coefficient scan: only the explicitly specified five-term
fibers and their constructive prime-only donors are evaluated. The
unbounded statement is proved in DISJOINT_PRIME_DONORS.md.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import isqrt, lcm, prod
from pathlib import Path
import hashlib
import json

HERE=Path(__file__).resolve().parent
EXAMPLE_PRIMES=(37,73,227,293,337,4297,22447,72937)
EXPECTED_INPUTS={
    '../odd-prime-pairing/ODD_PRIME_PAIRING_OBSTRUCTION.md':
        '7377b3494734c2b86e4c6c4329c6d89532e155e828e665ddd0341cc5df583139',
    '../odd-prime-pairing/signed_partition_fiber.py':
        'dd78f88c199e63fefdca469f1c2af50171c4262dafa5e956e95887e996cc694a',
    '../odd-prime-pairing/ODD_PRIME_PAIRING_CERTIFICATE.json':
        'ba01700c0aa5e9dd4fd8042e0d69140f419fbbc1958cfdaa353cb6fc7945cd03',
    '../canonical-coefficients/CANONICAL_INTERVAL_512.json':
        'ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb',
}


def prime_factors(n):
    out=[]
    p=2
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0:n//=p
        p+=1
    if n>1:out.append(n)
    return tuple(out)


def mu(n):
    factors=prime_factors(n)
    return 0 if any(n%(p*p)==0 for p in factors) else (-1)**len(factors)


def D(n):return prod(p+1 for p in prime_factors(n))


def term(u,m):
    assert u in (-1,0,1) and m>=1
    return 1 if u==-1 else (-1 if u==1 and m==1 else 0)


def paired_integer(counts):
    L=lcm(*counts)
    a=b=1
    for j,m in counts.items():
        u=mu(L//j)
        a*=term(u,m)
        b*=term(-u,m)
    return a+b


def weight(counts):
    assert max(counts.values())>=2
    L=lcm(*counts)
    assert mu(L)!=0
    return Q(paired_integer(counts),6*D(L))


def key(counts):return tuple(sorted(counts.items()))


def flatten(counts):
    out=Counter()
    for j,m in counts.items():
        assert mu(j)!=0
        if mu(j)==-1:out[1]+=j*m
        else:out[j]+=m
    return key(out)


def positive_even_divisors(N):
    divisors=[1]
    for p in prime_factors(N):
        if p!=2:divisors += [p*d for d in divisors]
    return sorted(j for j in divisors if j>1 and mu(j)==1)


def row(counts):
    return {'multiplicities':dict(sorted(counts.items())),
            'L':lcm(*counts),'T':paired_integer(counts),
            'reduced_weight':str(weight(counts))}


def example(q,old_rows):
    assert q>=37 and all(q%d for d in range(2,isqrt(q)+1))
    N=(q-7)//2
    J=positive_even_divisors(N)
    requests=defaultdict(list)
    original_keys=set();families=[]
    for j in J:
        assert j%7 and j%2 and mu(j)==1
        m=(q-7)//j
        assert m>=2 and m%2==0 and j*m+7==q
        patterns=({1:7},{3:1,1:4},{5:1,1:2},{3:2,1:1},{7:1})
        rows=[]
        for pattern in patterns:
            counts=Counter({j:m});counts.update(pattern)
            assert sum(a*b for a,b in counts.items())==q
            assert flatten(counts)==((1,7),(j,m))
            assert key(counts) not in original_keys
            original_keys.add(key(counts))
            rows.append(row(counts))
        assert [r['T'] for r in rows]==[1,-1,-1,0,-1]
        total=sum((Q(r['reduced_weight']) for r in rows),Q())
        repaired=(j%3==0 or j%5==0)
        assert (total<0)==repaired
        if repaired:
            for p in (3,5,7):requests[lcm(j,p)].append((j,p))
        else:
            assert total==Q(11,144*D(j))
        families.append({'j':j,'m':m,'original_rows':rows,
                         'original_total':str(total),'repaired':repaired})
    donor_keys=set();donors={};support_rows=[]
    for L,labels in sorted(requests.items()):
        labels.sort()
        assert 1<=len(labels)<=2
        primes=prime_factors(L)
        a,b=primes[:2];R=sum(primes[2:]);S=q-R
        assert a<=5
        if len(primes)%2==0:
            branch='even_support_L_equals_j'
            threshold=2*a*b+a
            assert all(j==L and p in (3,5) for j,p in labels)
        elif L%7==0:
            branch='odd_support_new_7'
            threshold=a*b+a
            assert len(labels)==1 and labels[0][1]==7
        else:
            branch='odd_support_new_3_or_5'
            threshold=2*a*b+a
            assert a==3 and b==5
            assert all(p in (3,5) for j,p in labels)
        assert S>=threshold
        beta=next(v for v in range(1,a+1) if (b*v-S)%a==0)
        alpha=(S-b*beta)//a
        donor_rows=[]
        for k,(j,p) in enumerate(labels):
            counts=Counter({a:alpha-k*b,b:beta+k*a})
            counts.update(primes[2:])
            assert min(counts.values())>=1
            assert sum(s*m for s,m in counts.items())==q
            assert all(mu(s)==-1 for s in counts)
            assert paired_integer(counts)==1
            assert lcm(*counts)==L
            assert key(counts) not in original_keys|donor_keys
            donor_keys.add(key(counts))
            value=weight(counts)
            assert value==Q(1,6*D(lcm(j,p)))
            donors[j,p]=value
            donor_rows.append({'request_j':j,'request_p':p,'k':k,**row(counts)})
        support_rows.append({'L':L,'prime_factors':primes,'request_count':len(labels),
                             'proof_branch':branch,'a':a,'b':b,'R':R,
                             'q_minus_R':S,'required_threshold':threshold,
                             'alpha':alpha,'beta':beta,'donors':donor_rows})
    combined_total=Q()
    for family in families:
        j=family['j']
        donor_mass=sum((donors[j,p] for p in (3,5,7)),Q()) if family['repaired'] else Q()
        block_total=Q(family['original_total'])+donor_mass
        expected=Q(1,6*D(j)) if family['repaired'] else Q(11,144*D(j))
        assert block_total==expected>0
        family['donor_mass']=str(donor_mass)
        family['positive_block_total']=str(block_total)
        combined_total+=block_total
    primes=[p for p in prime_factors(N) if p!=2]
    def even_sum(ps):
        return (prod((1+Q(1,p+1) for p in ps),start=Q(1))
                +prod((1-Q(1,p+1) for p in ps),start=Q(1)))/2
    E=even_sum(primes);E0=even_sum([p for p in primes if p not in (3,5)])
    closed=(24*E-13*E0-11)/144
    assert closed==combined_total
    answer={'q':q,'N':N,'eligible_j_count':len(J),
            'negative_fiber_count':sum(f['repaired'] for f in families),
            'original_partition_count':len(original_keys),'donor_count':len(donor_keys),
            'two_request_support_count':sum(s['request_count']==2 for s in support_rows),
            'families':families,'support_assignments':support_rows,
            'all_blocks_disjoint':True,'combined_positive_block_weight':str(combined_total),
            'closed_form':{'E':str(E),'E0':str(E0),'(24E-13E0-11)/144':str(closed)}}
    if q in old_rows:
        e=Q(old_rows[q]['e_n'])
        answer['previously_reviewed_e_q']=str(e)
        answer['remaining_complete_sum_after_new_blocks']=str(e-combined_total)
    return answer


def main():
    for name,expected in EXPECTED_INPUTS.items():
        assert hashlib.sha256((HERE/name).read_bytes()).hexdigest()==expected
    old=json.loads((HERE/'../canonical-coefficients/CANONICAL_INTERVAL_512.json').read_text())
    old_rows={r['n']:r for r in old['rows']}
    examples=[example(q,old_rows) for q in EXAMPLE_PRIMES]
    assert all(Q(e['remaining_complete_sum_after_new_blocks'])>0
               for e in examples if 'remaining_complete_sum_after_new_blocks' in e)
    result={'schema':'a086811-disjoint-prime-donors-v1',
            'status':'EXACT_AUTHOR_CERTIFICATE_NOT_YET_INDEPENDENTLY_REVIEWED',
            'scope':'Uniform positive blocks for all residual-seven single-positive-part fibers at prime degree; not complete prime-index positivity or Lean acceptance.',
            'source_formula':'Gallot-Moree-Hommersom, arXiv:0803.2483v1, Theorem 5; reduced weight T/(6 prod_(p|L)(p+1)).',
            'bound_inputs_sha256':EXPECTED_INPUTS,
            'quantifiers':'For each prime q>=37, all odd squarefree j>1 with mu(j)=1 dividing N=(q-7)/2 are treated simultaneously. Their repeated multiplicity is m=2N/j.',
            'examples':examples,
            'totals':{
                'example_prime_count':len(examples),
                'eligible_fiber_count':sum(e['eligible_j_count'] for e in examples),
                'negative_fiber_count':sum(e['negative_fiber_count'] for e in examples),
                'original_partition_count':sum(e['original_partition_count'] for e in examples),
                'donor_count':sum(e['donor_count'] for e in examples),
                'two_request_support_count':sum(e['two_request_support_count'] for e in examples)}}
    path=HERE/'DISJOINT_PRIME_DONORS_CERTIFICATE.json'
    path.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'totals':result['totals'],
                     'examples':[{k:v for k,v in e.items() if k not in ('families','support_assignments')}
                                 for e in examples]},indent=2))


if __name__=='__main__':main()
