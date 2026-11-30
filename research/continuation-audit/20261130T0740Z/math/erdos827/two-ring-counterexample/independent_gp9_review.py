#!/usr/bin/env python3
"""Independent exact review of the GP9 two-ring construction.

No author Python implementation is executed or imported; its bytes are
read only to bind its hash. Field inverses use rational Gaussian
elimination; geometry is reconstructed from the stated coordinates.
Independent dyadic intervals additionally check direct Cartesian areas
and circumradii.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import isqrt
from pathlib import Path
import hashlib
import json

HERE=Path(__file__).resolve().parent
AUTHOR_HASHES={
    'GP9_TWO_SATURATED_FANS.md':'c3c18c19faddbeeba8309c42b6d0a111d863f8eec8a5481be7168a5cb77d032f',
    'certify_gp9_two_saturated_fans.py':'cb0e9f4c45e487f7e125be19c0f2fcc17f5186c4cad1ccebb3bb84caac1dc22f',
    'GP9_TWO_SATURATED_FANS_CERTIFICATE.json':'e2cab170f6c0506a7e97a7ad5a93162d474f5c1ffed9ead7163f0b15b95f8460',
    'AUTHOR_MANIFEST.json':'89d243bc3546354c2fa5de7ee6376799b6ee58fcac938dabd91f0dc42f6b4630',
}
RAD=(1705,2130)
PRECISION=128
SCALE=1<<PRECISION
ZERO=(F(0),)*4
ONE=(F(1),F(0),F(0),F(0))


def field(*v):return tuple(F(x) for x in v)+(F(0),)*(4-len(v))


def add(u,v):return tuple(a+b for a,b in zip(u,v))


def scale(u,s):return tuple(a*F(s) for a in u)


def multiply(u,v):
    out=[F(0)]*4
    for i,a in enumerate(u):
        for j,b in enumerate(v):
            factor=1
            for bit,d in enumerate(RAD):
                if (i&j)&(1<<bit):factor*=d
            out[i^j]+=a*b*factor
    return tuple(out)


@cache
def inverse(u):
    assert u!=ZERO
    columns=[multiply(u,field(*(int(i==j) for i in range(4)))) for j in range(4)]
    matrix=[[columns[j][i] for j in range(4)]+[F(i==0)] for i in range(4)]
    for k in range(4):
        pivot=next(i for i in range(k,4) if matrix[i][k])
        matrix[k],matrix[pivot]=matrix[pivot],matrix[k]
        divisor=matrix[k][k]
        matrix[k]=[v/divisor for v in matrix[k]]
        for i in range(4):
            if i!=k:
                factor=matrix[i][k]
                matrix[i]=[a-factor*b for a,b in zip(matrix[i],matrix[k])]
    out=tuple(matrix[i][4] for i in range(4))
    assert multiply(u,out)==ONE
    return out


def product(vs):
    out=ONE
    for v in vs:out=multiply(out,v)
    return out


def iadd(x,y):return (x[0]+y[0],x[1]+y[1])
def ineg(x):return (-x[1],-x[0])
def isub(x,y):return iadd(x,ineg(y))
def imul(x,y):
    vals=[a*b for a in x for b in y]
    return min(vals),max(vals)
def iinv(x):
    assert not x[0]<=0<=x[1]
    return F(1)/x[1],F(1)/x[0]
def isquare(x):
    vals=(x[0]*x[0],x[1]*x[1])
    return (F(0) if x[0]<=0<=x[1] else min(vals),max(vals))
def sqrt_interval(x):
    assert x[0]>0
    lo=isqrt((x[0].numerator*SCALE*SCALE)//x[0].denominator)
    hi=isqrt((x[1].numerator*SCALE*SCALE)//x[1].denominator)+1
    result=(F(lo,SCALE),F(hi,SCALE))
    assert result[0]**2<=x[0] and result[1]**2>x[1]
    return result
def separation(x,value=F(0)):
    assert x[1]<value or x[0]>value
    return x[0]-value if x[0]>value else value-x[1]
def serialized(v):return [str(x) for x in v]


ROOT_INTERVALS=tuple(sqrt_interval((F(d),F(d))) for d in RAD)
BASIS_INTERVALS=((F(1),F(1)),*ROOT_INTERVALS,imul(*ROOT_INTERVALS))


def interval(v):
    out=(F(0),F(0))
    for a,b in zip(v,BASIS_INTERVALS):out=iadd(out,imul((a,a),b))
    return out


def independent_radius_squared(U,V,W):
    # Expanded symmetric formula, derived from Cartesian side lengths
    # and the hyperbola Vandermonde determinant in the review note.
    T=product((U,V,W))
    answer=add(T,inverse(T))
    for z in (U,V,W):answer=add(answer,add(z,inverse(z)))
    return scale(answer,F(1,4))


def components(edges,vertices):
    adjacency={i:set() for i in vertices}
    for i,j in edges:adjacency[i].add(j);adjacency[j].add(i)
    unseen=set(vertices);result=[]
    while unseen:
        todo=[min(unseen)];component=set()
        while todo:
            i=todo.pop()
            if i in component:continue
            component.add(i);todo.extend(adjacency[i]-component)
        unseen-=component;result.append(sorted(component))
    return sorted(result),{str(i):len(adjacency[i]) for i in vertices}


def run():
    initial={name:hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in AUTHOR_HASHES}
    assert initial==AUTHOR_HASHES
    author=json.loads((HERE/'GP9_TWO_SATURATED_FANS_CERTIFICATE.json').read_text())
    manifest=json.loads((HERE/'AUTHOR_MANIFEST.json').read_text())
    for item in manifest['files']:
        assert item['sha256']==initial[item['file']]
        assert item['bytes']==(HERE/item['file']).stat().st_size
    assert all(isqrt(d)**2!=d for d in (*RAD,RAD[0]*RAD[1]))
    # Coordinate constants are specified independently, not copied from
    # the author certificate's point arrays.
    U1=field(F(21,29),F(2,145))
    U4=field(F(21,29),F(-2,145))
    U2=field(F(36,29),0,F(7,290))
    U3=field(F(36,29),0,F(-7,290))
    W=field(6)
    assert add(U1,U4)==field(F(42,29)) and product((U1,U4))==field(F(1,5))
    assert add(U2,U3)==field(F(72,29)) and product((U2,U3))==field(F(3,10))
    for z in (U1,U4):assert add(add(scale(multiply(z,z),145),scale(z,-210)),field(29))==ZERO
    for z in (U2,U3):assert add(add(scale(multiply(z,z),290),scale(z,-720)),field(87))==ZERO
    U=(W,U1,U1,U2,U2,U3,U3,U4,U4)
    signs=(1,1,-1,1,-1,1,-1,1,-1)
    UI=tuple(interval(z) for z in U)
    assert all(v[0]>0 for v in UI)
    unique=(W,U1,U2,U3,U4)
    assert len(set(unique))==5
    for v,w in combinations((interval(z) for z in unique),2):
        assert v[1]<w[0] or w[1]<v[0]
    for i,point in enumerate(author['points']):
        assert point['label']==i and point['sign']==signs[i]
        assert field(*point['squared_parameter'])==U[i]
    for d,claimed in zip(RAD,author['field']['root_intervals']):
        a,b=map(F,claimed);assert 0<a<b and a*a<d<b*b
    for v,claimed in zip((U1,U2,U3,U4),author['U_intervals']):
        a,b=map(F,claimed);lo,hi=interval(v);assert a<=lo<=hi<=b
    t=[]
    for s,ui in zip(signs,UI):
        root=sqrt_interval(ui)
        t.append(root if s==1 else ineg(root))
    XY=tuple((v,iinv(v)) for v in t)
    triangles=tuple(combinations(range(9),3))
    radii={tri:independent_radius_squared(*(U[i] for i in tri)) for tri in triangles}
    classes=defaultdict(list)
    min_area=None;min_radius=None
    for tri,R2 in radii.items():
        i,j,k=tri
        dx1=isub(XY[j][0],XY[i][0]);dy1=isub(XY[j][1],XY[i][1])
        dx2=isub(XY[k][0],XY[i][0]);dy2=isub(XY[k][1],XY[i][1])
        det=isub(imul(dx1,dy2),imul(dy1,dx2))
        gap=separation(det);min_area=gap if min_area is None else min(min_area,gap)
        side=[]
        for a,b in combinations(tri,2):
            d2=iadd(isquare(isub(XY[a][0],XY[b][0])),isquare(isub(XY[a][1],XY[b][1])))
            assert d2[0]>0
            side.append(d2)
        numerator=imul(imul(side[0],side[1]),side[2])
        direct=imul(numerator,iinv(imul((F(4),F(4)),isquare(det))))
        exact=interval(R2);assert exact[0]>0
        assert max(direct[0],exact[0])<=min(direct[1],exact[1])
        min_radius=exact[0] if min_radius is None else min(min_radius,exact[0])
        classes[R2].append(tri)
    assert len(classes)==24 and len(radii)==84
    ordered=sorted((interval(r),r) for r in classes)
    radius_gap=min(ordered[i+1][0][0]-ordered[i][0][1] for i in range(len(ordered)-1))
    assert radius_gap>0
    author_class={}
    for cl in author['radius_classes']:
        key=field(*cl['radius_squared']);assert key in classes
        assert sorted(map(tuple,cl['triangles']))==sorted(classes[key])
        author_class[cl['id']]=key
    assert len(author_class)==24
    # Four-point circle exclusion uses independent exact field products.
    gp_rows=[];min_gp=None
    claimed_gp={tuple(r['labels']):r for r in author['general_position']['squared_product_checks']}
    for ids in combinations(range(9),4):
        exact=product(U[i] for i in ids)
        assert exact!=ONE
        bounds=interval(exact);gap=separation(bounds,F(1))
        min_gp=gap if min_gp is None else min(min_gp,gap)
        claimed=claimed_gp[ids];a,b=map(F,claimed['squared_product_interval'])
        assert a<=bounds[0]<=bounds[1]<=b
        assert F(claimed['separation_from_one'])==separation((a,b),F(1))
        gp_rows.append({'labels':ids,'exact_squared_product':serialized(exact),'independent_separation':str(gap)})
    assert len(claimed_gp)==126 and min_gp>F(2,25)
    claimed_min=min(F(r['separation_from_one']) for r in claimed_gp.values())
    assert claimed_min==F(author['general_position']['minimum_squared_product_separation'])>F(2,25)
    pairs=[];union_counts=Counter()
    for R2,group in classes.items():
        for first,second in combinations(group,2):
            union=len(set(first)|set(second));union_counts[union]+=1
            pairs.append((first,second))
    pair_set={tuple(sorted(pair)) for pair in pairs}
    assert len(pair_set)==192 and union_counts=={4:84,5:92,6:16}
    claimed_pair_set=set()
    for row in author['equal_radius_pairs']:
        first,second=map(tuple,row['triangles']);key=tuple(sorted((first,second)))
        assert key in pair_set and radii[first]==radii[second]==author_class[row['radius_class']]
        assert row['union_size']==len(set(first)|set(second))
        claimed_pair_set.add(key)
    assert claimed_pair_set==pair_set
    face_types=Counter()
    for ids in combinations(range(9),4):
        values=Counter(radii[tri] for tri in combinations(ids,3))
        face_types[tuple(sorted(values.values()))]+=1
    assert face_types=={(1,1,1,1):48,(1,1,2):72,(2,2):6}
    author_witness={tuple(r['labels']):r for r in author['all_five_set_witnesses']}
    five_rows=[]
    for ids in combinations(range(9),5):
        local=defaultdict(list)
        for tri in combinations(ids,3):local[radii[tri]].append(tri)
        collision=next(v[:2] for v in local.values() if len(v)>=2)
        claimed=author_witness[ids];first,second=map(tuple,claimed['witness'])
        assert first!=second and set(first)<=set(ids) and set(second)<=set(ids)
        assert radii[first]==radii[second]==author_class[claimed['radius_class']]
        five_rows.append({'labels':ids,'independent_witness':collision})
    assert len(author_witness)==len(five_rows)==126
    # Rebuild all fans, not just the two displayed color classes.
    fans=defaultdict(list)
    for tri,R2 in radii.items():
        for apex in tri:fans[apex,R2].append(tuple(i for i in tri if i!=apex))
    assert max(map(len,fans.values()))==8
    expected_r=field(F(120001,20184),0,0,F(553,756900))
    expected_s=field(F(120001,20184),0,0,F(-553,756900))
    assert expected_r!=expected_s
    fan_rows=[]
    for cl,expected in zip(author['fan_certificate'],(expected_r,expected_s)):
        assert field(*cl['radius_squared'])==expected
        edges=sorted(fans[0,expected]);assert edges==sorted(map(tuple,cl['edges'])) and len(edges)==8
        comps,degrees=components(edges,range(1,9))
        assert comps==cl['components'] and degrees==cl['degrees']
        assert sorted(map(len,comps))==[4,4] and set(degrees.values())=={2}
        claimed=tuple(map(F,cl['radius_squared_interval']));actual=interval(expected)
        assert claimed[0]<=actual[0]<=actual[1]<=claimed[1]
        fan_rows.append({'apex':0,'radius_squared':serialized(expected),'edges':edges,'components':comps,'degrees':degrees})
    assert not(set(fan_rows[0]['edges'])&set(fan_rows[1]['edges']))
    z=sqrt_interval(interval(scale(U1,6)))
    dual_gap=iadd(z,iinv(z));assert dual_gap[0]>0
    assert author['counts']=={
        'all_five_sets_bad':True,'equal_radius_pairs':192,'five_sets':126,
        'four_face_types':{'(1, 1, 1, 1)':48,'(1, 1, 2)':72,'(2, 2)':6},
        'four_sets':126,'maximum_fan_size':8,'pair_union_counts':{'4':84,'5':92,'6':16},
        'points':9,'radius_classes':24,'target_apex_saturated_fans':2,'triangles':84,'x_d22':6,'y_d4':0}
    assert {name:hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in AUTHOR_HASHES}==initial
    result={
        'status':'PASS','date':'2026-11-30','reviewer_role':'Independent geometry review; no author implementation imports',
        'scope':'Exact GP9 counterexample to size-independent disconnected-ring concentric-incircle rigidity; no >=13 or36-edge, Hamiltonian-only,37-point,or Lean claim.',
        'author_inputs_sha256':initial,
        'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'analytic_review_sha256':hashlib.sha256((HERE/'INDEPENDENT_GP9_REVIEW.md').read_bytes()).hexdigest(),
        'methods':['Rational 4-by-4 Gaussian inversion in the biquadratic field',
                   'Fresh 128-bit dyadic root enclosures, independently generated',
                   'Direct Cartesian interval side-length and area circumradius cross-check for all84 triples',
                   'Exact field product exclusions and independent interval bounds for all126 four-sets',
                   'Independent triangle radius partition, fan graphs,and exhaustive five-set witnesses'],
        'counts':author['counts'],
        'independent_root_intervals':[serialized(v) for v in ROOT_INTERVALS],
        'minimum_absolute_doubled_area_lower_bound':str(min_area),
        'minimum_radius_squared_lower_bound':str(min_radius),
        'minimum_distinct_radius_squared_separation_lower_bound':str(radius_gap),
        'minimum_four_set_squared_product_separation_lower_bound':str(min_gp),
        'all_four_set_separations_exceed_2_over_25':True,
        'dual_squared_line_distance_difference_interval':serialized(dual_gap),
        'fans':fan_rows,
        'all_five_sets_have_independent_witnesses':True,
        'independent_five_witnesses_sha256':hashlib.sha256(json.dumps(five_rows,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
        'independent_four_set_checks_sha256':hashlib.sha256(json.dumps(gp_rows,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
        'all_author_bytes_unchanged':True,
    }
    (HERE/'INDEPENDENT_GP9_REVIEW.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':'PASS','counts':result['counts'],
                      'minimum_four_set_separation_approximate':float(min_gp),
                      'minimum_radius_squared_separation_approximate':float(radius_gap),
                      'dual_squared_line_distance_difference_approximate':float(dual_gap[0])},indent=2))


if __name__=='__main__':run()
