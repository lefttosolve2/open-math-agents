#!/usr/bin/env python3
"""Review two signed means with every prime, including 2, and Newton cores."""
from fractions import Fraction as Q
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from math import isqrt, prod
from pathlib import Path
import json
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
EXPECTED = {
    'TAIL_BUDGET_OBSTRUCTION.md': '7e71ee9984bd032a88bab1bc57123133e339c28961f1d9fb43aa151603bf29b7',
    'targeted_signed_mean.py': '33645236477f29c5177deb0ef9ac6aa5a01b0fac051d36c4c57bf70be62e962e',
    'TARGETED_SIGNED_MEAN.json': '6d58886687c2f7759341ffca2f1ecdfbeb695db0fc11678e265535afdbe89582',
    '../canonical-coefficients/independent_interval_review.py': '83f40b99310bd3f960132ef6016c797e23900f18a37b2b81f1c38541ee181f11',
    '../canonical-coefficients/CANONICAL_INTERVAL_512.json': 'ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb',
    '../canonical-coefficients/inputs/DEGREE_COMPLETE_UV_BALANCE.md': 'f52e2a987780a6591b6759ce200ff6ea6fe5f94e779b1391c855f6296f1da727',
}
bindings = {}
for name, expected in EXPECTED.items():
    data = (HERE/name).read_bytes()
    actual = sha256(data).hexdigest()
    assert actual == expected, (name,actual)
    bindings[name] = {'sha256':actual,'bytes':len(data)}
spec = spec_from_file_location('prior_independent_newton', HERE/'../canonical-coefficients/independent_interval_review.py')
core = module_from_spec(spec)
spec.loader.exec_module(core)
author = json.loads((HERE/'TARGETED_SIGNED_MEAN.json').read_text())
canonical = json.loads((HERE/'../canonical-coefficients/CANONICAL_INTERVAL_512.json').read_text())
old = {r['n']:r for r in canonical['rows']}

def full_prime_mean(n):
    core.N = n
    primes = core.primes_through(n)
    small = [p for p in primes if p <= isqrt(n)]
    large = [p for p in primes if p > isqrt(n)]
    assert all(p*q > n for i,p in enumerate(large) for q in large[i+1:])
    denominator = prod(p+1 for p in primes)
    positive = negative = 0
    digest_rows = []
    for mask in range(1 << len(small)):
        selected = [p for i,p in enumerate(small) if mask & (1 << i)]
        weight = prod(p for i,p in enumerate(small) if not mask & (1 << i))
        r, inv = core.core_series(selected)
        left, right = r[:], inv[:]
        for p in reversed(large):
            core.multiply_mixture(left, inv, p)
            core.multiply_mixture(right, r, p)
        positive += weight*left[n]
        negative += weight*right[n]
        digest_rows.append(sha256(json.dumps([left[n],right[n],weight]).encode()).hexdigest())
        if n >= 100 and mask % 64 == 63:
            print(json.dumps({'n':n,'independent_full_prime_cores':mask+1,'of':1 << len(small)}),flush=True)
    return {
        'n':n,'all_primes':primes,'small_primes':small,'core_count':1 << len(small),
        'denominator_product':denominator,'core_target_digests':digest_rows,
        'normalized_R':str(Q(positive,denominator)),
        'normalized_inverse_R':str(Q(negative,denominator)),
        'squarefree_h':str(Q(positive+negative,2*denominator)),
        'signed_f':str(Q(positive-negative,2*denominator)),
    }

def literal_signed_mean(n):
    primes = core.primes_through(n)
    ds = [1]
    for p in primes:
        ds += [d*p for d in ds]
    total = Q()
    for d in ds:
        a, inv = [1]+[0]*n,[1]+[0]*n
        for j in range(1,n+1):
            if d % j:
                continue
            exponent = core.mu(d//j)
            for coeffs, sign in ((a,exponent),(inv,-exponent)):
                if sign == 1:
                    for k in range(n,j-1,-1):
                        coeffs[k] -= coeffs[k-j]
                elif sign == -1:
                    for k in range(j,n+1):
                        coeffs[k] += coeffs[k-j]
        total += Q(core.mu(d)*(a[n]-inv[n]),2*d)
    return total/prod((Q(p+1,p) for p in primes),start=Q(1)),len(ds)

small_checks = []
for n, expected in ((2,Q(-1,6)),(4,Q(-1,6)),(6,Q(-1,12)),(8,Q(-7,72))):
    new = full_prime_mean(n)
    direct,count = literal_signed_mean(n)
    assert Q(new['signed_f']) == direct == expected
    small_checks.append({'n':n,'f':str(direct),'full_squarefree_divisors':count})

rows = []
assert [r['n'] for r in author['rows']] == [106,466]
for claimed in author['rows']:
    n = claimed['n']
    row = full_prime_mean(n)
    f,h,e = Q(row['signed_f']),Q(row['squarefree_h']),Q(old[n]['e_n'])
    assert f == Q(claimed['signed_mean_f_n'])
    assert h == Q(claimed['squarefree_h_n']) == Q(old[n]['squarefree_h_n'])
    assert e == Q(claimed['previously_reviewed_e_n'])
    odd_R = Q(claimed['expected_R_coefficient'])
    odd_inv = Q(claimed['expected_inverse_R_coefficient'])
    assert Q(row['normalized_R']) == (2*odd_R+odd_inv)/3
    assert Q(row['normalized_inverse_R']) == (odd_R+2*odd_inv)/3
    assert f == (odd_R-odd_inv)/6 and h == (odd_R+odd_inv)/2
    assert e+f == Q(claimed['e_n_plus_f_n']) < 0
    assert 2*e+f == Q(claimed['twice_e_n_plus_f_n']) < 0
    assert h+f == Q(claimed['squarefree_h_n_plus_f_n']) < 0
    assert -f/e == Q(claimed['necessary_c_for_minus_f_le_c_times_e']) > 2
    row.update(e=str(e),e_plus_f=str(e+f),twice_e_plus_f=str(2*e+f),h_plus_f=str(h+f),necessary_multiplier=str(-f/e))
    rows.append(row)

tail_occurrences = []
for q,p,n in ((233,127,106),(953,487,466)):
    assert q-p==n and q<2*p<2*q
    assert all(t % d for t in (q,p) for d in range(2,isqrt(t)+1))
    tail_occurrences.append({'q':q,'p':p,'kernel_degree':n})
for name,expected in EXPECTED.items():
    assert sha256((HERE/name).read_bytes()).hexdigest()==expected

result = {
    'status':'PASS_INDEPENDENT_FULL_PRIME_SIGNED_MEAN_REVIEW',
    'scope':'Two targeted counterexamples to proposed pointwise kernel budgets, not to canonical positivity or the source signed-mean sign conjecture.',
    'bindings':bindings,'small_literal_normalization_checks':small_checks,
    'method':'Previously independent signed Newton cores; every prime including 2; descending large-prime mixtures; no author implementation imported or executed.',
    'target_rows':rows,'actual_prime_tail_occurrences':tail_occurrences,
    'review_note_sha256':sha256((HERE/'INDEPENDENT_SIGNED_MEAN_REVIEW.md').read_bytes()).hexdigest(),
    'reviewer_script_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
}
out = HERE/'INDEPENDENT_SIGNED_MEAN_REVIEW.json'
out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':result['status'],'target_degrees':[r['n'] for r in rows],'receipt_sha256':sha256(out.read_bytes()).hexdigest()}))
