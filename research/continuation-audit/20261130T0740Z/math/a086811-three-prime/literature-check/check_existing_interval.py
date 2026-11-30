#!/usr/bin/env python3
"""Small exact consequences of an already independently reviewed packet.

No new coefficient computation. The input supplies all exact canonical
and squarefree values and is hash-bound; this script only compares them.
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib
import json

HERE=Path(__file__).resolve().parent
SOURCE=HERE.parent/'canonical-coefficients/CANONICAL_INTERVAL_512.json'
SOURCE_SHA='ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==SOURCE_SHA
c=json.loads(SOURCE.read_text())
rows={row['n']:row for row in c['rows']}
out={'status':'EXACT_COROLLARIES_OF_FROZEN_REVIEWED_INPUT',
     'input_sha256':SOURCE_SHA,'interval':[2,512],
     'no_new_coefficient_computation':True,'quantities':{}}
for key in ('e_n','squarefree_h_n'):
    values=[(Q(row[key]),row['n']) for row in c['rows']]
    minimum=min(values);maximum=max(values)
    assert all(Q(1,81)<value<=Q(1,2) for value,n in values)
    out['quantities'][key]={'minimum':{'n':minimum[1],'value':str(minimum[0])},
        'maximum':{'n':maximum[1],'value':str(maximum[0])},
        'all_511_between_one_over_81_strict_and_one_half_inclusive':True}
out['negative_power_correction_example']={k:rows[30][k] for k in
    ('n','e_n','squarefree_h_n','prime_power_correction')}
assert Q(rows[30]['prime_power_correction'])==Q(-4093,40320)
checked=[]
for q in c['primes']:
    if q>2 and 2*q<=512:
        lhs=Q(rows[2*q]['squarefree_h_n'])
        rhs=Q(rows[2*q]['e_n'])+Q(rows[q]['e_n'])/2-Q(1,2*q*(q+1))
        assert lhs==rhs
        checked.append(q)
out['published_2011_lemma21_part2']={'primes_checked':checked,'all_exact_equalities_match':True}
(HERE/'FINITE_SOURCE_MATCH.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(json.dumps(out,indent=2,sort_keys=True))
