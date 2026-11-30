#!/usr/bin/env python3
"""Check a new signed Fourier consequence of a bound independent premise."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
EXPECTED = {
    'SIGNED_MODULUS_COROLLARY.md':'bec57b913fe35e9cc7387415910c06f43d341c00012851f0d5aa18401e16188e',
    'check_signed_modulus_corollary.py':'bdfd471441074a068af7e14ef1d6595456184c2fee190f6094dce80c68e743ec',
    'SIGNED_MODULUS_COROLLARY.json':'43346f74ac24b8e56e9d8234e2b76607d825f736a8d352aded5b689844a387d7',
    '../canonical-cutoff/inputs/FINITE_MODULUS_OBSTRUCTION.md':'823dab4f2e44722781ef8f848c9752dd032f226dac8da67149548214edb30521',
    '../canonical-cutoff/INDEPENDENT_REVIEW.json':'28955e0c1486342bd7710b48307b480569fc0a7702d7e073232e0c4bc0323483',
    '../canonical-cutoff/independent_cutoff_review.py':'d467564482b4a4019d61030551c568dd84318d5394d70f365085b701fa37a084',
}
bindings = {}
paths = {}
for name,expected in EXPECTED.items():
    path = HERE/name
    if not path.is_file():
        path = HERE.parents[2]/'continuation-audit/math/a086811-three-prime'/name.removeprefix('../')
    data = path.read_bytes()
    actual = sha256(data).hexdigest()
    assert actual==expected,(name,actual)
    paths[name]=path
    bindings[name]={'sha256':actual,'bytes':len(data)}
claimed=json.loads(paths['SIGNED_MODULUS_COROLLARY.json'].read_text())
prior=json.loads(paths['../canonical-cutoff/INDEPENDENT_REVIEW.json'].read_text())
assert prior['status']=='PASS' and prior['author_code_imported'] is False
proof=prior['inherited_fourier_premise_recomputed']
assert proof['factors_checked']==1023
K=proof['primitive_root_numerator']
box=proof['rational_enclosure']
lo,hi=(Q(a,box['denominator']) for a in box['numerators'])
assert Q(1,40)<lo<=hi<Q(1,30)
ps=(3,5,7,11,13,17,19,23,29,31)
assert all(all(p%d for d in range(2,isqrt(p)+1)) for p in ps)
M=prod(ps)
assert M==100280245065==claimed['M'] and K==37327641992==claimed['K']
assert gcd(K,M)==1 and M%2==1 and M%37!=0 and M>37
divisors=[(prod(s),(-1)**len(s),prod(p-1 for p in s)) for k in range(len(ps)+1) for s in combinations(ps,k)]
assert len(divisors)==1024 and len({d for d,mu,phi in divisors})==1024
assert all(0 < phi <= M and M-phi < M for d,mu,phi in divisors)
t0=sum((Q(mu,d) for d,mu,phi in divisors),Q())
t1=sum((Q(1,d) for d,mu,phi in divisors),Q())
Z=prod((Q(p+1,p) for p in ps),start=Q(1))
assert 0<t0<1 and t1==Z<3
assert t0==Q(claimed['residue_zero_value'])
assert t1==Q(claimed['residue_one_value'])==Q(claimed['Z_M'])
negative=Q(-31,12)/Z
positive=Q(29,12)/Z
assert negative==Q(claimed['even_negative_kernel_exists_below'])<-Q(9,10)<-Q(1,6)
assert positive==Q(claimed['even_positive_kernel_exists_above'])>Q(9,10)>0
assert [str(lo),str(hi)]==claimed['reviewed_M_times_derivative_interval']
assert claimed['specific_degrees_computed'] is False
assert claimed['reviewed_sine_factors_recomputed_by_this_script'] is False
assert claimed['witness_degree_interval_open']==[M,3*M]
# Boundary/parity examples illustrate the general lifting proof; they are NOT witnesses.
illustrations=[]
for r in (2,3,M-2,M-1):
    n=M+r if (M+r)%2==0 else 2*M+r
    assert M<n<3*M and n%2==0 and n%M==r
    illustrations.append({'residue':r,'even_representative':n,'is_claimed_witness':False})
result={
    'status':'PASS_INDEPENDENT_SIGNED_MODULUS_COROLLARY',
    'bindings':bindings,'M':M,'K':K,'divisors_checked':len(divisors),
    'reused_independent_fourier_interval':[str(lo),str(hi)],
    'sine_intervals_recomputed_here':False,'specific_witness_residue_or_degree_computed':False,
    'Z':str(Z),'t0':str(t0),'t1':str(t1),
    'existential_even_negative_strict_bound':str(negative),
    'existential_even_positive_strict_bound':str(positive),
    'lifting_boundary_illustrations_only':illustrations,
    'scope':'Fixed odd modulus omitting37 below either existential witness degree; no conclusion about the canonical signed mean or canonical nonnegativity.',
    'review_note_sha256':sha256((HERE/'INDEPENDENT_SIGNED_MODULUS_REVIEW.md').read_bytes()).hexdigest(),
    'reviewer_script_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
}
out=HERE/'INDEPENDENT_SIGNED_MODULUS_REVIEW.json'
out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':result['status'],'receipt_sha256':sha256(out.read_bytes()).hexdigest()}))
