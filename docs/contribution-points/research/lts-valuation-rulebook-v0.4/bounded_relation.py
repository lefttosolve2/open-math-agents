"""Independent exact relation checker for a bounded Boolean TEST domain.
It does not parse Lean, accept external attestations, or certify production
mathematical outcomes. All assignments to named abstract atoms are tested.
"""
import itertools
import re
from outcome_index import digest, wire, nonposting, require

ATOM=re.compile(r'[A-Za-z][A-Za-z0-9_]{0,31}',re.ASCII)
BINARY={'and','or','implies','iff'}
MAX_ATOMS=8
MAX_NODES=128
MAX_DEPTH=16


def validate(expr):
    atoms=set(); count=0
    def walk(e,depth):
        nonlocal count
        count+=1
        require(depth<=MAX_DEPTH and count<=MAX_NODES,'formula exceeds supported bound')
        require(type(e) is list and bool(e) and type(e[0]) is str,'invalid expression')
        op=e[0]
        if op=='atom':
            require(len(e)==2 and type(e[1]) is str and ATOM.fullmatch(e[1]) is not None,'invalid atom')
            atoms.add(e[1]); return
        if op in ('true','false'):
            require(len(e)==1,'invalid constant'); return
        if op=='not':
            require(len(e)==2,'invalid negation'); walk(e[1],depth+1); return
        require(op in BINARY and len(e)==3,'unsupported expression')
        walk(e[1],depth+1); walk(e[2],depth+1)
    walk(expr,1)
    require(len(atoms)<=MAX_ATOMS,'too many atoms')
    return atoms


def evaluate(e,assign):
    op=e[0]
    if op=='atom': return assign[e[1]]
    if op=='true': return True
    if op=='false': return False
    if op=='not': return not evaluate(e[1],assign)
    a,b=evaluate(e[1],assign),evaluate(e[2],assign)
    if op=='and': return a and b
    if op=='or': return a or b
    if op=='implies': return not a or b
    if op=='iff': return a==b
    raise AssertionError('unsupported validated operation')


def compare(left,right):
    base=dict(domain='bounded-boolean-fixture-v1',**nonposting())
    try:
        atoms=sorted(validate(left)|validate(right))
        require(len(atoms)<=MAX_ATOMS,'combined atom bound exceeded')
    except (ValueError,TypeError,RecursionError):
        return dict(base,status='unsupported_pending',fixture_relation=None)
    l_not_r=r_not_l=None; complements=True; n=0
    for bits in itertools.product((False,True),repeat=len(atoms)):
        assign=dict(zip(atoms,bits)); a,b=evaluate(left,assign),evaluate(right,assign); n+=1
        if a and not b and l_not_r is None: l_not_r=assign
        if b and not a and r_not_l is None: r_not_l=assign
        if a==b: complements=False
    l_implies=l_not_r is None; r_implies=r_not_l is None
    relation=('equivalent' if l_implies and r_implies else 'left_implies_right' if l_implies else
              'right_implies_left' if r_implies else 'neither_implication')
    return dict(base,status='exact_fixture_relation',fixture_relation=relation,
                left_digest=digest(wire(left)),right_digest=digest(wire(right)),assignments=n,
                counterexample_left_implies_right=l_not_r,counterexample_right_implies_left=r_not_l,
                complements=complements)
