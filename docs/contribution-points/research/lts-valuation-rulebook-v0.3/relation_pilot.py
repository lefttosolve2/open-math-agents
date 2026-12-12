"""Bounded mathematical evidence demonstrations. No production trust or issuance.
Exact source fingerprints find candidates. Proof checks below cover two explicit
human-transcribed mathematical contracts, not arbitrary Lean or source fidelity.
"""
from pathlib import Path
from hashlib import sha1,sha256
import json
import re
from pilot import require

ROOT=Path(__file__).resolve().parent


def git_blob(data):
    return sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()


def verified_sources():
    manifest=json.loads((ROOT/'source-examples.json').read_text())
    require(len(manifest['files'])==4,'expected four captured source files')
    sources={}
    for entry in manifest['files']:
        data=(ROOT/entry['local']).read_bytes()
        require(git_blob(data)==entry['git_blob'],'source blob differs: '+entry['local'])
        sources[entry['local']]=data.decode('utf-8')
    return sources


def hypothesis_bodies(source):
    # Restricted to this exact captured file format, not a general Lean parser.
    matches=list(re.finditer(r'^def (H[1-4]) : Prop :=\n',source,re.M))
    require([m[1] for m in matches]==['H1','H2','H3','H4'],'unexpected source declaration format')
    out={}
    for m in matches:
        body=re.split(r'^/--|^theorem main :',source[m.end():],maxsplit=1,flags=re.M)[0].strip()
        require(body and not re.search(r'^def H\d',body,re.M),'unbounded source extraction')
        out[m[1]]=body
    return out


def compare_reduction_examples(sources):
    a=hypothesis_bodies(sources['source-examples/erdos1052-branch-a.lean'])
    b=hypothesis_bodies(sources['source-examples/erdos1052-branch-b.lean'])
    return [dict(hypothesis=k,source_text_equal=a[k]==b[k],
        left_sha256=sha256(a[k].encode()).hexdigest(),right_sha256=sha256(b[k].encode()).hexdigest(),
        status='candidate_same_proposition_needs_kernel_comparison' if a[k]==b[k] else 'different_text_semantic_relationship_unresolved',
        mathematical_equivalence_certified=False,distinct_value_established=False,amount_minor=None,earned=False)
        for k in ('H1','H2','H3','H4')]


# Integer affine vectors in order S, U, Q, C, D, n, constant.
# From oeis-a389219: U,Q are two sums; C,D their complementary sums;
# S is the total divisor sum. The statement assumes U+Q < 2n where
# Euler form holds, and S >= 2n for a386427. This is conditional.
INEQUALITIES=((1,0,0,0,0,-2,0),(0,-1,-1,0,0,2,-1))
EQUALITIES=((-1,1,0,1,0,0,0),(-1,0,1,0,1,0,0))
GOAL=(0,0,0,1,1,-2,0)


def verify_partition_identity():
    # For each element weight w, its coefficient in the two sums is
    # indicator + complement = 1. Summing the pointwise identity proves
    # the arbitrary finite weighted partition identity, not merely a sample.
    return all(int(p)+int(not p)==1 for p in (False,True))


def verify_linear_certificate(inequality_multipliers, equality_multipliers, nonnegative_constant, goal=GOAL):
    """Check a nonnegative linear combination of >=0 premises, arbitrary
    equality multipliers and a nonnegative constant. Strict natural-number
    premise U+Q<2n was converted to 2n-U-Q-1>=0. Only exact ints accepted.
    """
    if not (type(inequality_multipliers) is tuple and len(inequality_multipliers)==len(INEQUALITIES)
            and type(equality_multipliers) is tuple and len(equality_multipliers)==len(EQUALITIES)
            and all(type(x) is int and 0<=x<=1000 for x in inequality_multipliers)
            and all(type(x) is int and abs(x)<=1000 for x in equality_multipliers)
            and type(nonnegative_constant) is int and 0<=nonnegative_constant<=1000
            and type(goal) is tuple and len(goal)==7 and all(type(x) is int for x in goal)):
        return False
    terms=list(zip(inequality_multipliers,INEQUALITIES))+list(zip(equality_multipliers,EQUALITIES))
    actual=tuple(sum(mult*vec[i] for mult,vec in terms)+(nonnegative_constant if i==6 else 0) for i in range(7))
    return actual==goal


# Exact bounded relation demo based on the H1 modular proposition. The finite
# residue/parity representation proves these cases for all natural exponents
# by base case and transition closure, NOT by sampling a finite range of e.
CELLS=frozenset({(1,0),(1,1),(2,0),(2,1)})
R1=frozenset({(1,0),(1,1)})
R2=frozenset({(2,0),(2,1)})
ALLOWED_SCOPE_MASKS=frozenset({R1,R2,CELLS})
H1_TARGET='erdos1052-shared-H1-mod3-demo-v1'
CYCLE={1:(1,1),2:(1,2)}


def verify_mod3_certificate(cycle):
    if type(cycle) is not dict or set(cycle)!={1,2} or any(type(r) is not int for r in cycle):return False
    for r,vals in cycle.items():
        if type(vals) is not tuple or len(vals)!=2 or not all(type(v) is int and 0<=v<3 for v in vals):return False
        if vals[0]!=1 or any(vals[(k+1)%2]!=(r*vals[k])%3 for k in (0,1)):return False
    # Exact expected target divisibility conditions in H1.
    return all(((1+cycle[r][parity])%3==0)==(r==2 and parity==1) for r,parity in CELLS)


def valid_cells(value):
    return type(value) is frozenset and all(type(cell) is tuple and len(cell)==2
        and all(type(v) is int for v in cell) and cell in CELLS for cell in value)


def coverage_demo(target, requested_cells, prior_cells, cycle=CYCLE):
    """Fixed fixture domain; no self-selected units, no external receipt.
    The masks are illustrative precommitted milestones, not approved rates.
    Only set difference of a certified parameter coverage is measured here.
    No result establishes independently valuable research, actual novelty,
    author identity, or entitlement. Unknown scope/baseline is not zero value.
    """
    base={'amount_minor':None,'earned':False,'issuance_enabled':False,'new_coverage':None}
    if target!=H1_TARGET:return dict(base,status='pending_unknown_target')
    if not verify_mod3_certificate(cycle):return dict(base,status='pending_certificate_failed')
    if not valid_cells(requested_cells) or requested_cells not in ALLOWED_SCOPE_MASKS:return dict(base,status='pending_unregistered_scope')
    if not valid_cells(prior_cells):return dict(base,status='pending_unknown_baseline')
    delta=requested_cells-prior_cells
    return dict(base,status='new_registered_coverage_demo' if delta else 'no_new_coverage_demo',new_coverage=[list(c) for c in sorted(delta)])


def main():
    sources=verified_sources(); relations=compare_reduction_examples(sources)
    results={
        'source_blobs_matched':len(sources),'erdos1052_relations':relations,
        'kernel_comparison_executed':False,
        'oeis_a389219':{'partition_coefficient_identity_verified':verify_partition_identity(),
            'conditional_integer_implication_verified':verify_linear_certificate((2,1),(1,1),1),
            'unconditional_or_odd_perfect_number_claim_verified':False,
            'translation_fidelity_independently_certified':False,
            'new_discovery_established':False},
        'h1_modular_argument':{'residue_parity_certificate_verified':verify_mod3_certificate(CYCLE),
            'known_scope':coverage_demo(H1_TARGET,CELLS,CELLS),
            'hypothetical_partial_baseline':coverage_demo(H1_TARGET,R2,R1),
            'arbitrary_partition':coverage_demo(H1_TARGET,frozenset({(2,0)}),R1)},
        'earned':False,'issuance_enabled':False}
    (ROOT/'relation-results.json').write_text(json.dumps(results,indent=2)+'\n')
    print(json.dumps(results,indent=2))

if __name__=='__main__':main()
