#!/usr/bin/env python3
"""Exact obstruction to a specified odd-prime partition pairing.

Enumerates the complete odd-part formula at the predetermined prime37,
checks its five-element flattening fiber, and recomputes that fiber from
the literal canonical divisor-weighted ordinary Euler factors. Imports
no prior evaluator or mathematical implementation.
"""
from collections import Counter
from fractions import Fraction as Q
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import hashlib
import json

HERE=Path(__file__).resolve().parent
DEGREE=37
PRIMES=tuple(n for n in range(2,DEGREE+1)
             if all(n%d for d in range(2,isqrt(n)+1)))


def mobius(n):
    answer=1
    for p in PRIMES:
        if n%p==0:
            n//=p
            if n%p==0:
                return 0
            answer=-answer
        if n==1:
            return answer
    raise AssertionError(('unfactored input',n))


def euler_factor(u,m):
    """[y^m](1-y)^u for u in {-1,0,1}, m>=1."""
    assert u in (-1,0,1) and m>=1
    return 1 if u==-1 else (-1 if u==1 and m==1 else 0)


def paired_term(counts,d):
    plus=minus=1
    for j,m in counts.items():
        u=mobius(d//j) if d%j==0 else 0
        plus*=euler_factor(u,m)
        minus*=euler_factor(-u,m)
    return plus+minus


def odd_partitions(total,minimum=1):
    if total==0:
        yield ()
    for j in range(minimum,total+1,2):
        for tail in odd_partitions(total-j,j):
            yield (j,)+tail


def prime_reduced_weight(parts):
    counts=Counter(parts)
    if max(counts.values())<2:
        return Q()
    L=lcm(*parts)
    if mobius(L)==0:
        return Q()
    assert gcd(*parts)==1
    return Q(paired_term(counts,L),6*prod(p+1 for p in PRIMES if L%p==0))


def flatten_negative(parts):
    out=[]
    for j in parts:
        mu=mobius(j)
        assert mu!=0
        out.extend([1]*j if mu==-1 else [j])
    return tuple(sorted(out))


def canonical_divisors():
    divisors=[1]
    for p in PRIMES:
        exponents=(1,p,p*p) if p==DEGREE else (1,p)
        divisors=[d*power for d in divisors for power in exponents]
    return divisors


def main():
    target=(1,)*7+(15,15)
    partition_rows=[];fiber=[];total=Q();positive=negative=zero=0
    count_odd=count_repeated=0
    for parts in odd_partitions(DEGREE):
        count_odd+=1
        counts=Counter(parts)
        if max(counts.values())>=2:
            count_repeated+=1
        weight=prime_reduced_weight(parts)
        total+=weight
        positive+=weight>0;negative+=weight<0;zero+=weight==0
        partition_rows.append([list(parts),str(weight)])
        if all(mobius(j)!=0 for j in parts) and flatten_negative(parts)==target:
            L=lcm(*parts)
            fiber.append({'multiplicities':dict(sorted(counts.items())),
                'L':L,'paired_Euler_integer_T':paired_term(counts,L),
                'prime_weight_denominator':prod(p+1 for p in PRIMES if L%p==0),
                'reduced_prime_contribution':str(weight)})
    assert len(fiber)==5
    assert total==Q(19073,544320)
    fiber_total=sum((Q(row['reduced_prime_contribution']) for row in fiber),Q())
    assert fiber_total==Q(-1,128)
    divisors=canonical_divisors()
    assert len(divisors)==6144
    D=prod((Q(p+1,p) for p in PRIMES),start=Q(1))
    for row in fiber:
        counts=row['multiplicities']
        literal=Q();nonzero=0
        for d in divisors:
            term=paired_term(counts,d)
            if term:
                nonzero+=1
                literal+=Q(term,d)
        literal/=2*D
        assert literal/3==Q(row['reduced_prime_contribution'])
        row['literal_full_canonical_partition_contribution']=str(literal)
        row['literal_divisors_enumerated']=len(divisors)
        row['literal_nonzero_divisor_count']=nonzero
    old_path=HERE.parent/'canonical-coefficients/CANONICAL_INTERVAL_512.json'
    old_sha=hashlib.sha256(old_path.read_bytes()).hexdigest()
    assert old_sha=='ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb'
    old=json.loads(old_path.read_text())
    old37=next(row for row in old['rows'] if row['n']==DEGREE)
    assert total==Q(old37['e_n'])
    result={
        'schema':'a086811-odd-prime-flattening-obstruction-v1',
        'status':'EXACT_AUTHOR_CERTIFICATE_NOT_YET_INDEPENDENTLY_REVIEWED',
        'scope':'A specified fiberwise pairing fails; the original prime-degree canonical coefficient remains positive. No all-index sign result or Lean acceptance.',
        'primary_source':{
            'authors':'Yves Gallot, Pieter Moree, Huib Hommersom',
            'title':'Value distribution of cyclotomic polynomial coefficients',
            'published_url':'https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf',
            'immutable_preprint_url':'https://arxiv.org/pdf/0803.2483v1',
            'result':'Theorem5, odd prime degree k>=3; normalization e_k=zeta(2) times the mean.',
        },
        'uniform_family':{
            'quantifiers':'For every integer t>=1 for which q=30*t+7 is prime.',
            'image_partition':'15^(2t),1^7',
            'fiber_size':5,'nonzero_terms':4,'reduced_prime_fiber_total':'-1/128',
            'positive_mass':'1/144','negative_mass_absolute':'17/1152',
            'scope_of_proof':'Uniformity is proved in the note using multiplicity2t>=2, not inferred from finite sampling.',
        },
        'degree':DEGREE,'prime_list':PRIMES,'fiber_rows':fiber,
        'fiber_total':str(fiber_total),'literal_ordinary_partition_fiber_total':str(3*fiber_total),
        'complete_odd_partition_formula':{
            'odd_partitions_enumerated':count_odd,
            'odd_partitions_with_repetition':count_repeated,
            'positive_weight_count':positive,'negative_weight_count':negative,'zero_weight_count':zero,
            'e37':str(total),'remaining_reduced_sum_after_fiber':str(total-fiber_total),
            'all_partition_weights_sha256':hashlib.sha256(json.dumps(partition_rows,separators=(',',':')).encode()).hexdigest(),
            'previous_reviewed_input_sha256':old_sha,
            'agrees_with_previous_independently_reviewed_e37':True,
        },
        'literal_divisor_verification':{'modulus':DEGREE*prod(PRIMES),'divisor_count':len(divisors),'normalizer_D37':str(D),'all_five_weights_match':True},
    }
    (HERE/'ODD_PRIME_PAIRING_CERTIFICATE.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'e37':str(total),'fiber_total':str(fiber_total),
        'odd_partitions':count_odd,'fiber_rows':fiber,'status':result['status']},indent=2))


if __name__=='__main__':main()
