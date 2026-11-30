#!/usr/bin/env python3
"""Exact independent replay of the prime-tail identity checkpoint."""
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
EXPECTED = {
    'FRONTIER.md': '4b517337159794e851ad7930bf260e07eebf52cbce3204ee8f99addc4627f67a',
    '../canonical-coefficients/inputs/DEGREE_COMPLETE_UV_BALANCE.md': 'f52e2a987780a6591b6759ce200ff6ea6fe5f94e779b1391c855f6296f1da727',
    '../canonical-coefficients/CANONICAL_INTERVAL_512.json': 'ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb',
    '../squarefree-support/SUPPORT_CUBES_CERTIFICATE.json': '86b668c860b645391b5e2e80ae4b5a6dce4cbeb2978fb54f3e6ee0fc5dcab69f',
    '../squarefree-support/INDEPENDENT_SUPPORT_REVIEW.json': '9db6e6a461ee570adac4bc54602ab639c39ae7d048ab973af19cac55a486233d',
    '../literature-check/LITERATURE_INDEPENDENT_REVIEW.json': 'd38ed062c873c0a6976b7fe54f3a26f1bba474a401929a53a6d0d08c8b6f526c',
}

def locate(name):
    local = HERE / name
    if local.is_file():
        return local
    # Author scratch and portable packet differ only for older input locations.
    return HERE.parents[2] / 'continuation-audit/math/a086811-three-prime' / name.removeprefix('../')

bindings = {}
paths = {}
for name, expected in EXPECTED.items():
    path = locate(name)
    data = path.read_bytes()
    actual = sha256(data).hexdigest()
    assert actual == expected, (name, actual)
    paths[name] = path
    bindings[name] = {'sha256': actual, 'bytes': len(data)}

@cache
def factors(d):
    out = []
    p = 2
    while p*p <= d:
        if d % p == 0:
            out.append(p)
            d //= p
            assert d % p != 0, 'Only squarefree inputs are used'
        p += 1
    if d > 1:
        out.append(d)
    return tuple(out)

def mu(d):
    return (-1)**len(factors(d))

@cache
def divisors(d):
    ps = factors(d)
    return tuple(sorted(prod(s) for k in range(len(ps)+1) for s in combinations(ps, k)))

def primes(bound):
    return tuple(p for p in range(3, bound+1, 2) if all(p % r for r in range(2, isqrt(p)+1)))

def Z(ps):
    return prod((Q(p+1,p) for p in ps), start=Q(1))

def subset_products(ps):
    return tuple(prod(s) for k in range(len(ps)+1) for s in combinations(ps,k))

@cache
def coefficients(d, n):
    assert n >= 2
    if d == 1:
        return 0, 1
    degree = prod(p-1 for p in factors(d))
    forward = n if n <= degree else None
    residue = n % d
    inverse = residue if residue <= d-degree else None
    limit = max((i for i in (forward, inverse) if i is not None), default=0)
    ram = [0] + [sum(u*mu(d//u) for u in divisors(d) if k % u == 0) for k in range(1, limit+1)]
    a, b = [1], [1]
    for k in range(1, limit+1):
        av = -sum(ram[j]*a[k-j] for j in range(1,k+1))
        bv = sum(ram[j]*b[k-j] for j in range(1,k+1))
        assert av % k == 0 and bv % k == 0
        a.append(av//k)
        b.append(bv//k)
    return (a[forward] if forward is not None else 0, b[inverse] if inverse is not None else 0)

@cache
def signed_mean(k):
    assert k >= 2 and k % 2 == 0
    ps = primes(k)
    return sum((Q(mu(d)*(coefficients(d,k)[0]-coefficients(d,k)[1]),d) for d in subset_products(ps)),Q()) / (6*Z(ps))

canonical = json.loads(paths['../canonical-coefficients/CANONICAL_INTERVAL_512.json'].read_text())
old = {r['n']: Q(r['e_n']) for r in canonical['rows']}
expected_cases = {
    5: (Q(1,6),Q(-1,24),Q(1,8)),
    7: (Q(1,12),Q(-1,36),Q(1,18)),
    19: (Q(37,576),Q(-47,2016),Q(55,1344)),
    37: (Q(2863,62208),Q(-2657,241920),Q(19073,544320)),
}
cases = []
for q, wanted in expected_cases.items():
    small = primes(q//2)
    G = sum((Q(sum(coefficients(d,q)),d) for d in subset_products(small)),Q())/(6*Z(small))
    tail_rows = [{'p': p, 'k':q-p, 'f':str(signed_mean(q-p)), 'term':str(signed_mean(q-p)/(p+1))} for p in primes(q-1) if 2*p > q]
    tail = sum((Q(r['term']) for r in tail_rows),Q())
    assert (G,tail,G+tail) == wanted
    assert G+tail == old[q]
    cases.append({'q':q,'G':str(G),'tail':str(tail),'e':str(G+tail),'tail_rows':tail_rows})
for k, expected in {6:Q(-1,12),8:Q(-7,72),14:Q(-1,16),18:Q(-613,12096)}.items():
    assert signed_mean(k) == expected

support = json.loads(paths['../squarefree-support/SUPPORT_CUBES_CERTIFICATE.json'].read_text())
table = support['negative_even_support']['separate_author_euler_table']
polynomial = reciprocal = 0
for row in table:
    d = row['d']
    a, b = coefficients(d,59)
    assert (a,b) == (row['C_d_coefficient'],row['inverse_C_d_coefficient'])
    polynomial += mu(1155//d)*a
    reciprocal += mu(1155//d)*b
assert len(table)==16 and polynomial==0 and reciprocal==-2
assert max(prod(p-1 for p in factors(d)) for d in divisors(1155))==480
period_examples = []
for n in (2369,4679):
    assert n > 480 and n % 2 == 1 and n % 1155 == 59
    aa = sum(mu(1155//d)*coefficients(d,n)[0] for d in divisors(1155))
    bb = sum(mu(1155//d)*coefficients(d,n)[1] for d in divisors(1155))
    assert aa==0 and bb==-2
    period_examples.append({'n':n,'polynomial':aa,'reciprocal':bb,'K':aa+bb})

result = {
    'status':'PASS_INDEPENDENT_PRIME_TAIL_AND_PERIOD_REVIEW',
    'scope':'Exact prime-tail identity and formal support-period consequence; no global sign theorem, interval extension or catalogue acceptance.',
    'bindings':bindings,
    'method':'Signed Newton recurrences from exact Ramanujan sums, normalized divisor averages, independent parity and period arguments.',
    'fixed_prime_cases':cases,
    'support_at_59':{'L':1155,'polynomial':polynomial,'reciprocal':reciprocal,'K':polynomial+reciprocal},
    'period_examples':period_examples,
    'review_note_sha256':sha256((HERE/'INDEPENDENT_FRONTIER_REVIEW.md').read_bytes()).hexdigest(),
    'reviewer_script_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
}
out = HERE/'INDEPENDENT_FRONTIER_REVIEW.json'
out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':result['status'],'fixed_prime_cases':len(cases),'receipt_sha256':sha256(out.read_bytes()).hexdigest()}))
