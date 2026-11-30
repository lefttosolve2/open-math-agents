#!/usr/bin/env python3
from collections import Counter,defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import importlib.util
import json

HERE=Path(__file__).resolve().parent
EXPECTED={
 'SUPPORT_CUBES.md':'5042c3f27ca6bd4212bcfc5e4fc617ee1034a6ae66b1c66197e359cba8e6585a',
 'support_cubes.py':'595fc23d3b668afa68ff43414c6845f6ed2f381f29fbe753c8669a6b1688a9df',
 'SUPPORT_CUBES_CERTIFICATE.json':'86b668c860b645391b5e2e80ae4b5a6dce4cbeb2978fb54f3e6ee0fc5dcab69f',
 '../odd-prime-pairing/independent_pairing_review.py':'b1b4b962f88a10ea427436a3de72a3730db4727d874b1cdd75b910cc88b2c01d',
 '../canonical-coefficients/CANONICAL_INTERVAL_512.json':'ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb',
}
bindings={}
for name,expected in EXPECTED.items():
 data=(HERE/name).read_bytes();actual=sha256(data).hexdigest();assert actual==expected,(name,actual)
 bindings[name]={'sha256':actual,'bytes':len(data)}
spec=importlib.util.spec_from_file_location('independent_weights',HERE/'../odd-prime-pairing/independent_pairing_review.py')
w=importlib.util.module_from_spec(spec);spec.loader.exec_module(w)
c=json.loads((HERE/'SUPPORT_CUBES_CERTIFICATE.json').read_text())
old=json.loads((HERE/'../canonical-coefficients/CANONICAL_INTERVAL_512.json').read_text())
old_rows={r['n']:Q(r['e_n']) for r in old['rows']}

@cache
def divisors(d):
 ps=tuple(w.factor(d));return tuple(sorted(prod(sub) for k in range(len(ps)+1) for sub in combinations(ps,k)))
def D(d):return prod(p+1 for p in w.factor(d))

@cache
def coefficients(d,q):
 assert w.mu(d)!=0
 if d==1:return (0,1)
 degree=prod(p-1 for p in w.factor(d))
 invdegree=d-degree
 residue=q%d
 forward=q if q<=degree else None
 inverse=residue if residue<=invdegree else None
 limit=max([n for n in (forward,inverse) if n is not None],default=0)
 ram=[0]+[sum(u*w.mu(d//u) for u in divisors(d) if k%u==0) for k in range(1,limit+1)]
 aa=[1];bb=[1]
 for n in range(1,limit+1):
  av=-sum(ram[k]*aa[n-k] for k in range(1,n+1));bv=sum(ram[k]*bb[n-k] for k in range(1,n+1))
  assert av%n==0 and bv%n==0
  aa.append(av//n);bb.append(bv//n)
 return (aa[forward] if forward is not None else 0,bb[inverse] if inverse is not None else 0)

def K(L,q):return sum(w.mu(L//d)*sum(coefficients(d,q)) for d in divisors(L))
def count(v):return w.weight(v)*6*D(lcm(*(j for j,m in v)))

full_counts=[]
for case in c['complete_support_group_examples']:
 q=case['q'];groups=defaultdict(int);number=0
 for v in w.vectors(q):
  number+=1
  if any(w.mu(j)==0 for j,m in v):continue
  t=count(v)
  if t:groups[lcm(*(j for j,m in v))]+=int(t)
 assert number==case['all_odd_partitions_enumerated']
 assert sorted(groups)==[r['L'] for r in case['support_rows']]
 for r in case['support_rows']:
  L=r['L'];assert groups[L]==K(L,q)==r['K']
  assert w.mu(L)==r['mu_L'] and Q(groups[L],6*D(L))==Q(r['reduced_support_weight'])
 total=sum((Q(v,6*D(L)) for L,v in groups.items()),Q())
 assert total==old_rows[q]==Q(case['complete_e_q'])
 full_counts.append({'q':q,'partitions':number,'support_groups':len(groups)})

negative=c['negative_even_support'];q=59;L=1155
allowed=tuple(d for d in divisors(L) if d<=q)
stack=[(0,q,())];exact=Counter();nonzero={};allowed_count=0
while stack:
 i,remaining,v=stack.pop()
 if i==len(allowed):
  if remaining:continue
  allowed_count+=1
  if lcm(*(j for j,m in v))!=L:continue
  t=count(v);assert t.denominator==1;t=int(t);exact[t]+=1
  if t:nonzero[v]=t
  continue
 part=allowed[i]
 for m in range(remaining//part+1):
  stack.append((i+1,remaining-m*part,v+(((part,m),) if m else ())))
assert exact==Counter({1:45,-1:47,0:259})
assert allowed_count==negative['partitions_using_allowed_parts']
assert sum(exact.values())==negative['partitions_with_exact_L']==351
assert nonzero=={tuple(sorted((int(j),m) for j,m in r['multiplicities'].items())):r['T'] for r in negative['nonzero_partition_rows']}
for r in negative['separate_author_euler_table']:
 a,b=coefficients(r['d'],q)
 assert (a,b)==(r['C_d_coefficient'],r['inverse_C_d_coefficient'])
 assert w.mu(L//r['d'])*(a+b)==r['contribution_to_K']
assert K(L,q)==-2 and Q(-2,6*D(L))==Q(negative['reduced_support_weight'])

for case in c['singleton_support_prefixes']:
 q=case['q'];total=Q(1,6)
 for row in case['single_prime_supports']:
  p=row['p'];assert K(p,q)==-1-int((q-1)%p==0)==row['K']
  total+=Q(row['K'],6*(p+1))
 assert total==Q(case['including_L1_total'])
assert Q(c['singleton_support_prefixes'][-1]['including_L1_total'])==Q(-1,3024)

for case in c['neighbor_cube_examples']:
 q,P=case['q'],case['P'];minus=case['neighbor']=='q-1'
 assert all(q%d for d in range(2,isqrt(q)+1)) and (q-1 if minus else q+1)%P==0
 total=Q()
 for row in case['support_rows']:
  L=row['L'];expected=(-2)**len(w.factor(L)) if minus else w.mu(L)
  assert K(L,q)==expected==row['K']
  assert Q(expected,6*D(L))==Q(row['reduced_support_weight'])
  total+=Q(expected,6*D(L))
 assert total==Q(case['cube_weight'])>0
for case in c['neighbor_cube_unions_and_exact_remainders']:
 q=case['q'];A=set(divisors(case['P_minus']));B=set(divisors(case['P_plus']))
 assert A&B=={1}
 direct=sum((Q(K(L,q),6*D(L)) for L in A|B),Q())
 assert direct==Q(case['union_weight'])==Q(case['minus_cube_weight'])+Q(case['plus_cube_weight'])-Q(1,6)
 assert old_rows[q]-direct==Q(case['exact_omitted_remainder'])

result={'status':'PASS_INDEPENDENT_NEWTON_AND_PARTITION_REVIEW','scope':'Support identities and partial support sums; full prime-index positivity remains open.','bindings':bindings,'method':'Signed Newton recurrences from Ramanujan sums; independent multiplicity vectors and repeated-class weights; exact period numerator-degree argument.','full_groupings':full_counts,'negative_even_support':{'q':59,'L':1155,'K':-2,'positive':45,'negative':47,'zero':259},'neighbor_cubes_checked':len(c['neighbor_cube_examples']),'unions_checked':len(c['neighbor_cube_unions_and_exact_remainders']),'analytic_review_sha256':sha256((HERE/'INDEPENDENT_SUPPORT_REVIEW.md').read_bytes()).hexdigest(),'reviewer_script_sha256':sha256(Path(__file__).read_bytes()).hexdigest()}
out=HERE/'INDEPENDENT_SUPPORT_REVIEW.json';out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':result['status'],'receipt_sha256':sha256(out.read_bytes()).hexdigest(),'negative_even_support':result['negative_even_support']}))
