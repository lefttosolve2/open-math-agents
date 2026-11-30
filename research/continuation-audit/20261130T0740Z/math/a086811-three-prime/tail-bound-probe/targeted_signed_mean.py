#!/usr/bin/env python3
"""Two predetermined signed-mean stress cases for a possible tail bound.

Implements the pinned U/V large-prime mixtures for R_d and 1/R_d,
retaining all odd primes through each target. No coefficient interval
is exported; only the two exact target rows and core-array digests.
"""
from fractions import Fraction as Q
from math import isqrt,prod
from pathlib import Path
import hashlib
import json

HERE=Path(__file__).resolve().parent
TARGETS=(106,466)
TAIL_OCCURRENCES={106:(233,127),466:(953,487)}
OLD_SHA='ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb'
UV_SHA='f52e2a987780a6591b6759ce200ff6ea6fe5f94e779b1391c855f6296f1da727'


def cores(primes):
    out=[(1,(),prod(primes))]
    for mask in range(1,1<<len(primes)):
        chosen=tuple(p for i,p in enumerate(primes) if mask>>i&1)
        out.append((prod(chosen),chosen,prod(p for i,p in enumerate(primes) if not(mask>>i&1))))
    return out


def core_series(chosen,N,sign):
    divisors=[(1,1)]
    for p in chosen:divisors += [(p*d,-mu) for d,mu in divisors]
    out=[1]+[0]*N
    for d,mu in sorted(divisors):
        if d>N:continue
        if sign*mu==1:
            for n in range(N,d-1,-1):out[n]-=out[n-d]
        else:
            for n in range(d,N+1):out[n]+=out[n-d]
    return out


def mixture(poly,core,p,N):
    out=[(p+1)*v for v in poly]
    for j in range(1,N//p+1):
        coefficient=core[j]
        if coefficient:
            shift=j*p
            for n in range(shift,N+1):out[n]+=coefficient*poly[n-shift]
    return out


def evaluate(N,old):
    assert N%2==0
    primes=tuple(p for p in range(3,N+1,2) if all(p%d for d in range(2,isqrt(p)+1)))
    cut=isqrt(N)
    small=tuple(p for p in primes if p<=cut)
    large=tuple(p for p in primes if p>cut)
    denominator=prod(p+1 for p in primes)
    r_total=f_total=0;digests=[]
    for b,chosen,weight in cores(small):
        R=core_series(chosen,N,1);F=core_series(chosen,N,-1)
        # Truncated formal inverse check at the target boundary.
        assert sum(R[j]*F[N-j] for j in range(N+1))==0
        r_mix=R;f_mix=F
        for p in large:
            r_mix=mixture(r_mix,F,p,N)
            f_mix=mixture(f_mix,R,p,N)
        r_total+=weight*r_mix[N]
        f_total+=weight*f_mix[N]
        digests.append([b,hashlib.sha256(json.dumps([R,F],separators=(',',':')).encode()).hexdigest()])
    expected_R=Q(r_total,denominator);expected_F=Q(f_total,denominator)
    signed=(expected_R-expected_F)/6
    squarefree=(expected_R+expected_F)/2
    e=Q(old['e_n'])
    assert squarefree==Q(old['squarefree_h_n'])
    q,p=TAIL_OCCURRENCES[N]
    assert q-p==N and q<2*p and p<q
    assert all(all(v%d for d in range(2,isqrt(v)+1)) for v in (q,p))
    return {'n':N,'cutoff':cut,'odd_primes':primes,'small_primes':small,'core_count':len(digests),
            'expected_R_coefficient':str(expected_R),'expected_inverse_R_coefficient':str(expected_F),
            'signed_mean_f_n':str(signed),'squarefree_h_n':str(squarefree),
            'previously_reviewed_e_n':str(e),'e_n_plus_f_n':str(e+signed),
            'twice_e_n_plus_f_n':str(2*e+signed),
            'squarefree_h_n_plus_f_n':str(squarefree+signed),
            'necessary_c_for_minus_f_le_c_times_e':str(-signed/e),
            'candidate_minus_f_le_e_holds':-signed<=e,
            'candidate_minus_f_le_twice_e_holds':-signed<=2*e,
            'candidate_minus_f_le_squarefree_h_holds':-signed<=squarefree,
            'signed_mean_at_least_minus_one_sixth':signed>=Q(-1,6),
            'actual_prime_tail_occurrence':{'q':q,'p':p,'q_minus_p':N,'weight':str(Q(1,p+1))},
            'all_odd_prime_denominator':denominator,'core_digests':digests}


def main():
    old_path=HERE/'../canonical-coefficients/CANONICAL_INTERVAL_512.json'
    uv_path=HERE/'../canonical-coefficients/inputs/DEGREE_COMPLETE_UV_BALANCE.md'
    assert hashlib.sha256(old_path.read_bytes()).hexdigest()==OLD_SHA
    assert hashlib.sha256(uv_path.read_bytes()).hexdigest()==UV_SHA
    old=json.loads(old_path.read_text());by_n={r['n']:r for r in old['rows']}
    rows=[evaluate(n,by_n[n]) for n in TARGETS]
    assert all(Q(row['e_n_plus_f_n'])<0 and Q(row['twice_e_n_plus_f_n'])<0
               and Q(row['squarefree_h_n_plus_f_n'])<0 for row in rows)
    result={'schema':'a086811-targeted-signed-mean-v1',
            'status':'AUTHOR_EXACT_CALCULATION_NOT_YET_INDEPENDENTLY_REVIEWED',
            'source':'Gallot-Moree-Hommersom arXiv:0803.2483v1 Theorem6, even-degree odd-divisor formula; pinned repository U/V mixture.',
            'candidate':'For all even n>=2, -f_n <= e_n.',
            'bound_inputs_sha256':{'../canonical-coefficients/CANONICAL_INTERVAL_512.json':OLD_SHA,
                                  '../canonical-coefficients/inputs/DEGREE_COMPLETE_UV_BALANCE.md':UV_SHA},
            'rows':rows}
    (HERE/'TARGETED_SIGNED_MEAN.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps([{k:v for k,v in r.items() if k not in ('core_digests','odd_primes','all_odd_prime_denominator')}
                      for r in rows],indent=2))


if __name__=='__main__':main()
