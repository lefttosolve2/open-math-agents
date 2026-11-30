#!/usr/bin/env python3
"""Independent finite review of the frozen four-cycle follow-up.

No author modules are imported. The GP10 radii are recomputed in Q(alpha).
GP7's already independently proved equality pattern is reused without
replaying its Taylor/Banach proof. Bounds use coin-change dynamic programming;
full cross graphs are enumerated by their row-neighbor choices.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha1, sha256
from itertools import combinations, product
from math import comb, isqrt
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
EXPECTED = {
    "FOUR_CYCLE_INDEPENDENT_REVIEW.md": "38e8ec156ab43f3a8752e168ab7af75236605dab1e1673e4181292a38ef74749",
    "followup-review-sources/SOURCE_BINDINGS.json": "a3e7234a6ba25f8070d5b41d734c998d09770bc846bcaab4181136fd9a936b19",
    "TWO_RADIUS_SIX_CYCLE_EXCLUSION.md": "27b631aa385fef066a68b6bc8e1dbc43760c6d880ca8a8fd4605eb41aad1180b",
    "INDEPENDENT_REVIEW.json": "3b589420a712ca427d9ec24bb5dffd79ef7da6f519d7e2c988d9597ff341b862",
    "MULTIPLICITY_AND_FOUR_CYCLE_FOLLOWUP.md": "7cdf4584ec593d7c0af3946ed9322ac764915f8eee8cc81ffbea9dc255deda25",
    "verify_four_cycle_followup.py": "e964df14f3ba68b556f044eca3d1251bdf829695ef86bcf0bdf71334399f19d4",
    "FOUR_CYCLE_FOLLOWUP_CERTIFICATE.json": "efad684cae797a2eb248d78f8bffa7848fddc3ff7af70659e9c59a3fd8d783b2",
    "followup-inputs/GP7_HALL_OBSTRUCTION_CERTIFICATE.json": "3a290e76ef94375775586e9ffbf61622635434599bfbdb0acc110023797ca92a",
    "followup-inputs/GP10_ALL_BAD_CERTIFICATE.json": "4554ef9e489193f71ed3b32d8f537f8824d33a74562c3b0f19a2114a599f3013",
    "followup-inputs/GP7_PRIOR_INDEPENDENT_REVIEW.json": "36cff85441d0ab1955e6aca6e6cf8d96a8ae06d6df69841b3696276b3a398b0c",
    "followup-inputs/GP10_PRIOR_INDEPENDENT_REVIEW.json": "79410e05c4d07c6ddfca11957d5700c4c5a638295500e7479d5c31ccd9898789",
}
S, T = Q(271, 120), Q(1, 120)  # alpha^2 = S*alpha+T.


def add(u, v):
    return u[0]+v[0], u[1]+v[1]


def mul(u, v):
    return u[0]*v[0]+T*u[1]*v[1], u[0]*v[1]+u[1]*v[0]+S*u[1]*v[1]


def inv(u):
    norm = u[0]*u[0]+S*u[0]*u[1]-T*u[1]*u[1]
    assert norm
    return (u[0]+S*u[1])/norm, -u[1]/norm


def fp(values):
    out = Q(1), Q(0)
    for value in values:
        out = mul(out, value)
    return out


def gp10_radii(cert):
    assert isqrt(73921)**2 != 73921
    magnitudes = [(Q(1),Q(0)), (Q(0),Q(1)), (Q(3),Q(0)),
                  (Q(4),Q(0)), (Q(10),Q(0))]
    labels = cert["points"]
    assert [p["label"] for p in labels] == list(range(10))
    for i in range(0,10,2):
        assert labels[i]["squared_parameter"] == labels[i+1]["squared_parameter"]
        assert labels[i]["sign"] == 1 and labels[i+1]["sign"] == -1
    actual = {}
    for indices in combinations(range(10),3):
        u,v,w = [magnitudes[i//2] for i in indices]
        numerator = fp(add(mul(a,b),(Q(1),Q(0))) for a,b in ((u,v),(v,w),(w,u)))
        denominator = fp((u,v,w,(Q(4),Q(0))))
        actual[indices] = mul(numerator,inv(denominator))
    published = {tuple(row["triangle"]):(Q(row["squared_radius"]["constant"]),
                 Q(row["squared_radius"]["alpha_coefficient"])) for row in cert["triangle_radii"]}
    assert actual == published and len(actual) == 120
    return actual


def components(vertices, edges):
    parent = {i:i for i in vertices}
    degree = Counter()
    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    for a,b in edges:
        parent[find(a)] = find(b)
        degree[a] += 1; degree[b] += 1
    grouped = defaultdict(list)
    for v in vertices:
        if degree[v]:
            grouped[find(v)].append(v)
    return sorted(tuple(sorted(vs)) for vs in grouped.values()), degree


def inspect_fans(n, radii):
    rings_count = 0
    triangle_components = 0
    marks = []
    for apex in range(n):
        groups = defaultdict(list)
        for edge in combinations([v for v in range(n) if v != apex],2):
            groups[radii[tuple(sorted((apex,*edge)))]].append(edge)
        for radius,edges in groups.items():
            comps,degree = components([v for v in range(n) if v != apex],edges)
            assert max(degree.values()) <= 2
            triangles = [vs for vs in comps if len(vs)==3 and all(degree[v]==2 for v in vs)]
            rings = [vs for vs in comps if len(vs)==4 and all(degree[v]==2 for v in vs)]
            rings_count += len(rings); triangle_components += len(triangles)
            for u,v in combinations(rings,2):
                cross = Counter(radii[tuple(sorted((apex,i,j)))] for i in u for j in v)
                assert sum(cross.values()) == 16 and radius not in cross
                marks.append({"apex":apex,"rings":[list(u),list(v)],
                    "cross_class_sizes":sorted(cross.values()),
                    "ordered_cross_energy":sum(k*(k-1) for k in cross.values())})
    x=0
    for four in combinations(range(n),4):
        classes=Counter(radii[t] for t in combinations(four,3))
        x += sorted(classes.values()) == [2,2]
    return {"fan_four_cycles":rings_count,"marks":marks,
            "total_marked_cross_energy":sum(m["ordered_cross_energy"] for m in marks)}, triangle_components, x


def partition_dp(total, cap):
    counts=[0]*(total+1); counts[0]=1
    best=[None]*(total+1); best[0]=0
    for part in range(1,cap+1):
        for k in range(part,total+1):
            counts[k] += counts[k-part]
            if best[k-part] is not None:
                candidate=best[k-part]+part*(part-1)
                if best[k] is None or candidate>best[k]:best[k]=candidate
    return counts[total],best[total]


def full_cross_graphs():
    result=Counter()
    choices=list(combinations(range(4),2))
    for rows in product(choices,repeat=4):
        if any(sum(j in r for r in rows)!=2 for j in range(4)):
            continue
        edges=[(i,4+j) for i,js in enumerate(rows) for j in js]
        comps,degree=components(range(8),edges)
        assert all(degree[i]==2 for i in range(8))
        lengths=tuple(sorted(map(len,comps)))
        assert lengths in ((8,),(4,4))
        result[lengths]+=1
        # Each component has equally many vertices on the two sides.
        assert all(sum(v<4 for v in c)==sum(v>=4 for v in c) for c in comps)
    assert result == Counter({(8,):72,(4,4):18})
    # Formal coefficient cancellation from v_i=c_(i-1)+c_i-a.
    for length in (4,8):
        coefficients=[0]*(length+1)
        for i in range(length):
            sign=(-1)**i
            coefficients[i]+=sign
            coefficients[(i-1)%length]+=sign
            coefficients[-1]-=sign
        assert not any(coefficients)
    return {"C8":result[(8,)],"two_C4":result[(4,4)],"total":sum(result.values())}


def main():
    bound={}
    for name,expected in EXPECTED.items():
        data=(ROOT/name).read_bytes(); actual=sha256(data).hexdigest()
        assert actual==expected,name
        bound[name]={"bytes":len(data),"sha256":actual}
    for row in json.loads((ROOT/"followup-review-sources/SOURCE_BINDINGS.json").read_text())["files"]:
        data=(ROOT/row["local_path"]).read_bytes()
        assert len(data)==row["bytes"] and sha256(data).hexdigest()==row["sha256"]
        assert sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==row["git_blob"]
        bound[row["local_path"]]={"bytes":len(data),"sha256":row["sha256"],"git_blob":row["git_blob"],"commit":row["commit"]}
    original=json.loads((ROOT/"FOUR_CYCLE_FOLLOWUP_CERTIFICATE.json").read_text())
    g10=json.loads((ROOT/"followup-inputs/GP10_ALL_BAD_CERTIFICATE.json").read_text())
    g7=json.loads((ROOT/"followup-inputs/GP7_HALL_OBSTRUCTION_CERTIFICATE.json").read_text())
    for name in ("GP7","GP10"):
        prior=json.loads((ROOT/("followup-inputs/"+name+"_PRIOR_INDEPENDENT_REVIEW.json")).read_text())
        assert str(prior["result"]).startswith("PASS")
    exact10=gp10_radii(g10)
    result10,t10,x10=inspect_fans(10,exact10)
    exact7={t:("unique",*t) for t in combinations(range(7),3)}
    for i,pair in enumerate(g7["prescribed_equal_pairs"]):
        for t in pair:exact7[tuple(t)]=( "prescribed",i)
    result7,t7,x7=inspect_fans(7,exact7)
    assert result10==original["GP10"] and result7==original["GP7"]
    assert t7==t10==0 and x7==0 and x10==10
    assert result10["fan_four_cycles"]==60 and result10["total_marked_cross_energy"]==96
    assert len(result10["marks"])==2
    for mark in result10["marks"]:
        assert mark["apex"] in (2,3)
        assert all(all((i^1) in ring for i in ring) for ring in mark["rings"])

    # Abstract endpoint splits: one shared-edge pattern, two disjoint-edge patterns.
    splits=[]
    for left in combinations(range(4),2):
        right=tuple(sorted(set(range(4))-set(left)))
        if left>=right:continue
        if all((a in left)!=(b in left) for a,b in ((0,1),(2,3))):
            splits.append([list(left),list(right)])
    assert len(splits)==2
    for cap,maximum in ((7,86),(8,112)):
        count,best=partition_dp(16,cap)
        assert best==maximum
        assert original["cross_energy_partition_bounds"][str(cap)]["maximum"]==best
        assert original["cross_energy_partition_bounds"][str(cap)]["partitions_checked"]==count
    cluster_rows=original["nine_ring_center_partitions"]
    seen=set()
    for row in cluster_rows:
        parts=tuple(row["parts"])
        assert parts==tuple(sorted(parts,reverse=True)) and sum(parts)==9 and max(parts)<=6
        assert parts not in seen;seen.add(parts)
        z=sum(comb(t,2) for t in parts)
        cost=sum(comb(2*t,2) for t in parts)
        assert z==row["same_center_pairs"] and cost==row["forced_parallelograms"]
        assert cost==4*z+9
    count,_=partition_dp(9,6)
    assert len(cluster_rows)==count==26
    assert max(r["same_center_pairs"] for r in cluster_rows)==18
    assert 864*58-46620==3492 and 3492//42==83
    assert Q(2,5)-Q(3,8)==Q(1,40)
    mixed_conic_cases=0
    for s in range(4,38):
        for p in range(s//2+1):
            m=p*(comb(s-2,3)-(p-1)*(s-4))
            assert m>=0
            assert 8*(s-6)*comb(p,2)<=3*m
            mixed_conic_cases+=1
    assert comb(14,2)==91>83 and (83-9)//4==18
    assert 86*comb(9,2)+26*18==3564
    assert 112*comb(9,2)-3564==468
    graphs=full_cross_graphs()
    result={
        "schema":"erdos827-four-cycle-independent-review-v1","status":"PASS",
        "method":"Independent ordinary geometric/source review, Q(alpha) reconstruction of all GP10 radii, union-find fan reconstruction, full 2-regular K4,4 subgraph enumeration, and dynamic-programming partition counts. No author code imported.",
        "source_dependency":{"x":"d22, the two-pair four-set count; every charged nondegenerate noncyclic parallelogram contributes exactly one such four-set",
            "mixed_conic_inequality":"864K>=46620+F+19delta+42x+226y+(4/5)U+V/40",
            "at_K58":{"residual":3492,"x_upper_bound":83},
            "finite_seven_parameter_certificate_needed_for_this_bound":False,
            "status":"Pinned ordinary mathematical premise; no claim of new Lean verification."},
        "manual_geometric_checks":[
            "GP gives a simple fan graph of degree at most two. At a degree-two vertex, adjacent centers are distinct and sum to the shared chord endpoint sum; the diameter degeneracy cannot supply two centers.",
            "Alternating center cancellation makes every fan C4 a parallelogram. Eight cross edges between two C4 components make every cross degree two; the cycle cancellations force equal sums of the two four-point sets, hence equal centers.",
            "For two distinct equal-radius triangles and a chosen shared apex, a shared-edge pair admits at most one triangular-component mark and a disjoint-edge pair at most two. Summing gives only P<=4N4+4N5=E1+2N5.",
            "Two antipodal pairs about one center form a nondegenerate parallelogram in GP. Equal opposite-face areas make the ratio of the two paired circumradii the ratio of the diagonal lengths. Equality would put all four vertices on a circle, excluded by GP.",
            "Parallelogram centers are unique. For one fixed fan with c C4 components and z same-center component pairs, distinct center clusters therefore give disjoint four-set charges and x>=sum choose(2t_i,2)=4z+c.",
            "The mixed-conic x bound uses section4 equation(5), its nonnegative slack terms and the exact 5H=2U+V identity. It does not use the later section5 finite conic-size theorem."
        ],
        "independent_finite_checks":{"full_cross_graphs":graphs,"disjoint_endpoint_splits":splits,
            "mixed_conic_coefficient_cases_through_s37":mixed_conic_cases,
            "energy_cap7":{"partitions":partition_dp(16,7)[0],"maximum":86},
            "energy_cap8":{"partitions":partition_dp(16,8)[0],"maximum":112},
            "nine_ring_center_partitions_checked":26,
            "K58_nine_ring_bound":{"same_center_pairs_at_most":18,"different_center_pairs_at_least":18,"marked_energy_at_most":3564,"improvement_over_degree_only":468}},
        "GP10":{"radii_reconstructed_in_Q_alpha":120,"fan_result":result10,"triangle_components":t10,"two_pair_four_sets":x10,"ring_centers_in_two_marks":"origin, checked from the exact paired point labels"},
        "GP7":{"fan_result":result7,"triangle_components":t7,"two_pair_four_sets":x7,"geometry_premise":"Previously independently certified equality pattern and separation. Taylor/Banach existence and all exclusion intervals were not rerun."},
        "limits":["No theorem about all possible saturated fan cycle decompositions is obtained; longer-cycle cases remain.","The 3564 bound assumes the specified K58 nine-C4 branch of a single fan.","The same parallelogram can contribute at many apices, so x>=4z+c must not be summed over fans without a further multiplicity bound.","Both P inequalities are upper bounds; no lower coverage of E1 is obtained and no 4W subtraction is justified.","The GP7 and GP10 examples check definitions, not attainability of the GP37 endpoint or sharpness of the marked bounds.","No registered H3 closure, official acceptance, or Lean proof is claimed."],
        "bound_files":bound,
        "independent_checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest()
    }
    out=ROOT/"FOUR_CYCLE_INDEPENDENT_REVIEW.json"
    out.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print(json.dumps({"status":"PASS","GP10_radii":120,"full_cross_graphs":graphs,
        "marked_bound":3564,"receipt_bytes":out.stat().st_size,"receipt_sha256":sha256(out.read_bytes()).hexdigest()}))


if __name__=="__main__":main()
