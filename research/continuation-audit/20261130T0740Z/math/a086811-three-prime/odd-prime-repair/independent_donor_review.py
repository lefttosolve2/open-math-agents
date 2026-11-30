#!/usr/bin/env python3
"""Independent review: exact certificates plus source-bound analytic proof."""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import importlib.util
import json

HERE=Path(__file__).resolve().parent
EXPECTED={
 'DISJOINT_PRIME_DONORS.md':'e1bcb45d0257697e7a27cb65e8b2fcb7da68a29c25c38909ef4e3b0c6a682520',
 'disjoint_prime_donors.py':'4478f418f718046a42e267cb215ab437c49d67839b9c81e311220d49dc0a2c79',
 'DISJOINT_PRIME_DONORS_CERTIFICATE.json':'2b30c20f569406e3f0fa9e555dce499ab5de20564370202a5ac7952d2f232cb9',
 '../odd-prime-pairing/independent_pairing_review.py':'b1b4b962f88a10ea427436a3de72a3730db4727d874b1cdd75b910cc88b2c01d',
 '../odd-prime-pairing/INDEPENDENT_PAIRING_REVIEW.json':'59f1289e7a854e3858bb19aad3927c7b286b443fd481a14d5c8157870affd4c1',
 '../literature-check/LITERATURE_INDEPENDENT_REVIEW.json':'d38ed062c873c0a6976b7fe54f3a26f1bba474a401929a53a6d0d08c8b6f526c',
}
bindings={}
for name,expected in EXPECTED.items():
 data=(HERE/name).read_bytes(); actual=sha256(data).hexdigest()
 assert actual==expected,(name,actual)
 bindings[name]={'sha256':actual,'bytes':len(data)}
spec=importlib.util.spec_from_file_location('independent_weights',HERE/'../odd-prime-pairing/independent_pairing_review.py')
weights=importlib.util.module_from_spec(spec);spec.loader.exec_module(weights)
certificate=json.loads((HERE/'DISJOINT_PRIME_DONORS_CERTIFICATE.json').read_text())

def vector(row):return tuple(sorted((int(j),m) for j,m in row['multiplicities'].items()))
def support(v):return tuple(sorted({p for j,m in v for p in weights.factor(j)}))
def denom(ps):return prod(p+1 for p in ps)
def check_row(row,q):
 v=vector(row)
 assert all(m>=1 and isinstance(m,int) for _,m in v)
 assert sum(j*m for j,m in v)==q
 w=weights.weight(v)
 assert w==Q(row['reduced_weight'])
 ps=support(v)
 assert prod(ps)==row['L']
 assert w*6*denom(ps)==row['T']
 return v,w

reviews=[];totals=defaultdict(int)
for example in certificate['examples']:
 q=example['q'];N=(q-7)//2
 assert all(q%d for d in range(2,isqrt(q)+1))
 assert N==example['N']
 primes=tuple(p for p in weights.factor(N) if p>2)
 eligible=sorted(prod(subset) for size in range(2,len(primes)+1,2) for subset in combinations(primes,size))
 assert eligible==[f['j'] for f in example['families']]
 original=set();requests=defaultdict(list);blocks={}
 for family in example['families']:
  j=family['j'];m=2*N//j
  assert m==family['m'] and m>=2 and m%2==0 and j%7
  expected_vectors=[]
  for remainder in [((1,7),),((1,4),(3,1)),((1,2),(5,1)),((1,1),(3,2)),((7,1),)]:
   expected_vectors.append(tuple(sorted(((j,m),)+remainder)))
  observed=[check_row(row,q) for row in family['original_rows']]
  assert [v for v,w in observed]==expected_vectors
  total=sum((w for v,w in observed),Q())
  assert total==Q(family['original_total'])
  repaired=(j%3==0 or j%5==0)
  assert repaired==family['repaired']==(total<0)
  for v,w in observed:
   assert v not in original;original.add(v)
  if repaired:
   for p in (3,5,7):requests[tuple(sorted(set(weights.factor(j))|{p}))].append((j,p))
  blocks[j]=total
 assigned=set();labels_seen=set();coin_representations=0;branches=set()
 for group in example['support_assignments']:
  ps=tuple(group['prime_factors']);labels=sorted(requests[ps]);h=len(labels)
  assert h==group['request_count'] and 1<=h<=2
  a,b=ps[:2];R=sum(ps[2:]);S=q-R
  assert (a,b,R,S)==(group['a'],group['b'],group['R'],group['q_minus_R'])
  assert S>=h*a*b+a
  # Exhaustive positive solutions independently verify donor availability.
  coins={(u,(S-a*u)//b) for u in range(1,(S-b)//a+1) if (S-a*u)%b==0}
  assert len(coins)>=h
  coin_representations+=len(coins)
  assert len(group['donors'])==h
  for donor,label in zip(group['donors'],labels):
   assert (donor['request_j'],donor['request_p'])==label
   assert label not in labels_seen;labels_seen.add(label)
   v,w=check_row(donor,q);counts=dict(v)
   assert support(v)==ps and set(counts)==set(ps)
   assert (counts[a],counts[b]) in coins
   assert all(counts[p]==1 for p in ps[2:])
   assert v not in original and v not in assigned;assigned.add(v)
   assert w==Q(1,6*denom(ps))
   blocks[label[0]]+=w
  branches.add(group['proof_branch'])
 assert labels_seen=={label for request_list in requests.values() for label in request_list}
 for family in example['families']:
  j=family['j'];D=denom(weights.factor(j))
  expected=Q(1,6*D) if family['repaired'] else Q(11,144*D)
  assert blocks[j]==expected==Q(family['positive_block_total'])
 total=sum(blocks.values(),Q())
 assert total==Q(example['combined_positive_block_weight'])
 E=sum((Q(1,denom(subset)) for size in range(0,len(primes)+1,2) for subset in combinations(primes,size)),Q())
 smaller=tuple(p for p in primes if p not in (3,5))
 E0=sum((Q(1,denom(subset)) for size in range(0,len(smaller)+1,2) for subset in combinations(smaller,size)),Q())
 assert total==(24*E-13*E0-11)/144
 assert E==Q(example['closed_form']['E']) and E0==Q(example['closed_form']['E0'])
 assert len(original)==example['original_partition_count']
 assert len(assigned)==example['donor_count']
 collisions=sum(len(v)==2 for v in requests.values())
 assert collisions==example['two_request_support_count']
 if 'previously_reviewed_e_q' in example:
  assert Q(example['previously_reviewed_e_q'])-total==Q(example['remaining_complete_sum_after_new_blocks'])>0
 reviews.append({'q':q,'fibers':len(eligible),'original_partitions':len(original),'donors':len(assigned),'two_request_supports':collisions,'all_positive_coin_representations_checked':coin_representations,'branches':sorted(branches),'extracted_weight':str(total)})
 totals['fibers']+=len(eligible);totals['original_partitions']+=len(original);totals['donors']+=len(assigned);totals['two_request_supports']+=collisions
assert dict(totals)=={'fibers':36,'original_partitions':180,'donors':90,'two_request_supports':19}
result={'status':'PASS_INDEPENDENT_ARITHMETIC_AND_UNIFORM_ANALYTIC_REVIEW','scope':'Disjoint positive blocks for the specified residual-seven family. Neither full prime-index positivity nor an e_q lower bound follows.','method':'Independent repeated-class weights and exhaustive positive two-coin representations; direct even-subset sums; no author evaluator imported.','bindings':bindings,'examples':reviews,'totals':dict(totals),'analytic_review_sha256':sha256((HERE/'INDEPENDENT_DONOR_REVIEW.md').read_bytes()).hexdigest(),'reviewer_script_sha256':sha256(Path(__file__).read_bytes()).hexdigest()}
out=HERE/'INDEPENDENT_DONOR_REVIEW.json';out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':result['status'],'totals':dict(totals),'receipt_sha256':sha256(out.read_bytes()).hexdigest()}))
