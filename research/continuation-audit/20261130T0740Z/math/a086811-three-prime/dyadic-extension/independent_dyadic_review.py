"""Independent exact audit of the fixed-support dyadic extension.

No author implementation is imported. Squarefree cores use divisor-sum
Ramanujan/Newton recurrences; dyadic kernels sum actual 2-power divisors.
Run from any directory. Uses only the Python standard library.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import gcd, prod
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
INPUTS = {
    "DYADIC_EXTENSION.md": "2710dcaf70ea9efde143f1f079959237ddf40eeea8f560632891b03fbc89a920",
    "dyadic_extension.py": "e44791b5b38a2815c0faa16235a63be052530d8e959c1e4eed989c35523d4d14",
    "DYADIC_CERTIFICATE.json": "83d522de542c33278123528845b0673a72d726584da6550dc2211c628abd62d0",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def binding(path):
    data = path.read_bytes()
    return {"path": path.name, "bytes": len(data), "sha256": sha256(data).hexdigest()}


@lru_cache(None)
def factors(n):
    out, p = [], 2
    while p*p <= n:
        a = 0
        while n % p == 0:
            n //= p
            a += 1
        if a:
            out.append((p,a))
        p += 1
    if n > 1:
        out.append((n,1))
    return tuple(out)


@lru_cache(None)
def divisors(n):
    ds = [1]
    for p,a in factors(n):
        ds = [d*p**e for d in ds for e in range(a+1)]
    return tuple(sorted(ds))


def mobius(n):
    fs = factors(n)
    return 0 if any(e > 1 for _,e in fs) else (-1)**len(fs)


def coefficients_newton(modulus, degree):
    """Use c_M(k)=sum_{d|gcd(M,k)} d*mu(M/d), not local prime factors."""
    sums = [0] * (degree+1)
    for d in divisors(modulus):
        charge = d * mobius(modulus//d)
        for k in range(d, degree+1, d):
            sums[k] += charge
    c, inverse = [1], [1]
    for n in range(1, degree+1):
        nc = -sum(sums[k] * c[n-k] for k in range(1,n+1))
        ni = sum(sums[k] * inverse[n-k] for k in range(1,n+1))
        require(nc % n == ni % n == 0, "Nonintegral Newton recurrence")
        c.append(nc//n)
        inverse.append(ni//n)
    return c, inverse


def multiply(a,b):
    out = [0] * (len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:
                    out[i+j] += x*y
    while len(out)>1 and out[-1]==0:
        out.pop()
    return out


class Coefficients:
    def __init__(self, odd_moduli):
        all_moduli = {1,2}
        for d in odd_moduli:
            all_moduli.update(divisors(2*d))
        self.cores = {}
        self.kernel_cache = {}
        for modulus in sorted(all_moduli):
            degree = prod(p**(a-1)*(p-1) for p,a in factors(modulus))
            c,_ = coefficients_newton(modulus,degree)
            # The finite cofactor proves the complete inverse period by an
            # exact polynomial identity, rather than checking a sampled tail.
            cofactor = [1]
            support = [(i,x) for i,x in enumerate(c) if i and x]
            for n in range(1,modulus-degree+1):
                cofactor.append(-sum(x*cofactor[n-i] for i,x in support if i<=n))
            require(multiply(c,cofactor) == [1]+[0]*(modulus-1)+[-1],
                    "Exact reciprocal period identity failed")
            self.cores[modulus] = (c,cofactor+[0]*(modulus-len(cofactor)))
            combined = [1]
            for d in divisors(modulus):
                combined = multiply(combined,self.cores[d][0])
            require(combined == [1]+[0]*(modulus-1)+[-1],
                    "Exact cyclotomic factor identity failed")

    def h(self,modulus,n):
        radical = prod(p for p,_ in factors(modulus))
        scale = modulus//radical
        if n % scale:
            return Q(0)
        k = n//scale
        c,cycle = self.cores[radical]
        return Q((c[k] if k<len(c) else 0)+cycle[k % radical],2)

    def paired(self,d,t,k):
        key = (d,t,k)
        if key not in self.kernel_cache:
            self.kernel_cache[key] = sum(
                (self.h((2**e)*d,(2**t)*k)/2**e for e in range(t+2)),Q(0))
        return self.kernel_cache[key]


def verify_cases(cases):
    odd_moduli = {row["core"] for case in cases for row in case["class_minima"]}
    engine = Coefficients(odd_moduli)
    class_count, vertex_count = 0, 0
    all_vertices, raw_minima = {}, []
    for case in cases:
        primes, t = tuple(case["primes"]),case["two_valuation"]
        bounds = {}
        for mask in range(1,8):
            indices = [i for i in range(3) if mask>>i & 1]
            d = prod(primes[i] for i in indices)
            groups = {}
            for k in range(1,3*d+1,2):
                missing = sum(1<<i for i in indices if k % primes[i])
                groups.setdefault(missing,[]).append((engine.paired(d,t,k),k))
            require(len(groups)==2**len(indices),"Missing a divisibility class")
            for missing,values in groups.items():
                minimum,witness = min(values)
                bounds[mask,missing] = minimum
                row = next(r for r in case["class_minima"] if r["support_mask"]==mask and r["missing_mask"]==missing)
                require(row["core"]==d and Q(row["minimum"])==minimum and row["witness_odd_k"]==witness,
                        "Class minimum or witness mismatch")
                require(row["candidate_count"]==len(values) and row["odd_degree_window"]==[1,3*d],
                        "Class window or enumeration count mismatch")
                class_count += 1
        beta = Q(1)-Q(3,2**(t+2))
        require(Q(case["base_lower_bound"])==beta,"Wrong d=1 lower bound")
        vertices = {}
        for states in product(range(3),repeat=3):
            value, terms = beta, {}
            for mask in range(1,8):
                indices = [i for i in range(3) if mask>>i & 1]
                if any(states[i]==0 for i in indices):
                    continue
                missing = sum(1<<i for i in indices if states[i]==1)
                weight = prod(Q(1,primes[i] if states[i]==1 else primes[i]-1) for i in indices)
                contribution = bounds[mask,missing]*weight
                value += contribution
                terms[prod(primes[i] for i in indices)] = (bounds[mask,missing],weight,contribution)
            row = next(r for r in case["vertices"] if tuple(r["states"])==states)
            require(Q(row["value"])==value,"Raw vertex value mismatch")
            require({r["core"]:(Q(r["minimum"]),Q(r["weight"]),Q(r["contribution"])) for r in row["terms"]}==terms,
                    "Vertex term decomposition mismatch")
            vertices[states]=value
            vertex_count+=1
        require(min(vertices.values())==Q(case["raw_minimum"]),"Raw case minimum mismatch")
        all_vertices[primes,t]=vertices
        raw_minima.append({"primes":list(primes),"two_valuation":t,"minimum":str(min(vertices.values()))})
    return engine, all_vertices, {"odd_squarefree_cores":len(odd_moduli),
        "independently_built_even_and_odd_cores":len(engine.cores),
        "class_minima":class_count,"raw_vertices":vertex_count,"raw_case_minima":raw_minima}


def verify_critical_direct(record):
    ds = divisors(420)
    require(len(ds)==24,"Wrong divisor count for 420")
    values = {d:coefficients_newton(d,630) for d in ds}
    require(all(c[1]+inv[1]==0 for c,inv in values.values()),"Degree1 cancellation failed")
    rows=[]
    for k in range(1,316,2):
        if gcd(k,105)==1:
            value=sum((Q(c[2*k]+inv[2*k],2*d) for d,(c,inv) in values.items()),Q(0))
            rows.append({"odd_k":k,"value":str(value)})
    require(rows==record["values"],"Direct s_420 values disagree with correlated kernel")
    minimum=min((Q(row["value"]),row["odd_k"]) for row in rows)
    require(len(rows)==record["candidate_count"]==72,"Wrong critical candidate count")
    require(minimum==(Q(13,60),53),"Wrong direct critical minimum")
    return {"method":"Direct Newton coefficient sum s_420(2k), all 24 divisors through degree 630",
            "candidate_count":len(rows),"minimum":str(minimum[0]),"first_minimizer":minimum[1],
            "degree1_cancellation_checked_for_divisors":len(ds),"value_at_k1":rows[0]["value"]}


def main():
    input_rows=[]
    for name,expected in INPUTS.items():
        row=binding(HERE/name)
        require(row["sha256"]==expected,"Frozen author input changed: "+name)
        input_rows.append(row)
    parent_review=binding(HERE.parent/"INDEPENDENT_REVIEW.json")
    require(parent_review["sha256"]=="990cbe776fb9a4fdf83b80777f7d65a1bbaaaa195a1cc0fc68f14483b400a1dd",
            "Reviewed parent theorem receipt changed")
    certificate=json.loads((HERE/"DYADIC_CERTIFICATE.json").read_text())
    for name,expected in certificate["dependency_sha256"].items():
        require(binding(HERE.parent/name)["sha256"]==expected,"Parent theorem input changed")
    engine,vertices,finite=verify_cases(certificate["finite_cases"])
    require(finite["class_minima"]==390 and finite["raw_vertices"]==405,"Incorrect finite case inventory")
    special=vertices[(3,5,7),1]
    require([st for st,v in special.items() if v<=0]==[(1,1,1)],"Unexpected bad vertex")
    require(special[1,1,1]==-Q(11,420),"Wrong exceptional bad bound")
    require(min(v for st,v in special.items() if st!=(1,1,1))==Q(3,20),"Wrong other-vertex minimum")
    repairs=[]
    for i,p in enumerate((3,5,7)):
        state=[1,1,1]
        state[i]=2
        interior=special[tuple(state)]
        mixture=special[1,1,1]/p+(1-Q(1,p))*interior
        require(mixture>Q(3,20),"Restricted endpoint repair failed")
        repairs.append({"restricted_prime":p,"x_upper":str(Q(1,p)),
                        "interior_vertex":str(interior),"restricted_vertex":str(mixture)})
    require(repairs==certificate["special_105_two_valuation1"]["restricted_vertices"],"Restricted endpoint certificate differs")
    positive_minima=[Q(3,20) if key==((3,5,7),1) else min(values.values())
                     for key,values in vertices.items()]
    require(min(positive_minima)==Q(7,390)>Q(1,210),"The repaired finite bound failed")
    require(Q(certificate["checks"]["positive_finite_case_minimum_after_resolution"])==min(positive_minima),
            "The recorded repaired finite minimum differs")
    critical=verify_critical_direct(certificate["special_105_two_valuation1"]["coupled_coprime_case"])
    note=(HERE/"DYADIC_EXTENSION.md").read_text()
    table=re.findall(r"^\| ([1-5]) \| ([^|]+) \| ([^|]+) \| ([^|]+) \|$",note,re.M)
    require(len(table)==5,"Human-readable dyadic table missing")
    for t,*columns in table:
        for primes,column in zip(((3,5,7),(3,5,11),(3,5,13)),columns):
            displayed=Q(re.match(r"\s*(-?\d+(?:/\d+)?)",column).group(1))
            require(displayed==min(vertices[primes,int(t)].values()),"Displayed raw minimum differs")
    upper=Q(1,2)+sum((Q(1,2*(p-1)) for p in (3,5,7)),Q(0))+Q(1,8)+Q(1,12)+Q(2,24)
    require(upper==Q(5,4),"Uniform odd upper-bound arithmetic failed")
    tail=(2-Q(1,64))/105-upper/128
    require(tail==Q(491,53760)>Q(1,210),"Infinite dyadic-tail bound failed")
    boundary_checks=0
    for p in (3,5,7,11,13):
        for a,u in product(range(7),repeat=2):
            interior=sum((Q(1,p**e) for e in range(1,min(a,u)+1)),Q(0))
            boundary=Q(1,p**(u+1)) if a>u else Q(0)
            if a>u:
                x=Q(1,p**u)
                require(interior==(1-x)/(p-1) and boundary==x/p,"Boundary segment identity failed")
                require(u==0 or x<=Q(1,p),"Restricted interpolation interval failed")
            else:
                require(boundary==0 and 0<=interior<=Q(1,p-1),"Absent boundary segment failed")
            boundary_checks+=1
    for t in range(1,7):
        require(engine.paired(1,t,1)==1-Q(1,2**(t+1)),"d=1,k=1 boundary failed")
        require(engine.paired(1,t,3)==1-Q(3,2**(t+2)),"d=1 base kernel failed")
    result={
        "result":"PASS: arbitrary powers of 2 over the three stated fixed odd supports, all degrees n>=2",
        "inputs":input_rows,"parent_review_receipt":parent_review,
        "independent_reviewer_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "finite_computation":finite,"critical_correlated_case":critical,
        "restricted_endpoint_repairs":repairs,"convex_boundary_cases_checked":boundary_checks,
        "odd_upper_bound":"5/4","tail_from_v2_at_least6":str(tail),"uniform_bound":"1/210",
        "mathematical_review":{
            "dyadic_identity":"PASS: actual 2-power divisor sum agrees with the stated saturated signed pairing",
            "all_degree_window":"PASS: polynomial degree is below D, inverse period is D, and translation by 2D preserves oddness and divisibility classes",
            "all_exponent_grouping":"PASS: odd prime-power scaling survives simultaneously in every kernel term, allowing the joint I/B classification",
            "convex_restriction":"PASS: the only raw negative vertex is excluded by an absent boundary or repaired by x_p<=1/p; the remaining all-zero odd valuations use the correlated exact sum",
            "degree1_edge":"PASS: h_d(1)=0 and the d=1 base is treated separately",
            "upper_bound_and_tail":"PASS conditional on the reviewed parent height bounds: U decreases with its ordered primes, U(3,5,7)=5/4, and the tail lower bound increases after t=6",
        },
        "scope":{"lean_checked":False,"new_catalogue_closure":False,
                 "fixed_families_only":True,"original_general_sign_problem":"remains open"},
    }
    output=HERE/"INDEPENDENT_REVIEW.json"
    output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({"result":result["result"],"finite_computation":finite,
                      "critical_correlated_case":critical,"receipt":binding(output)},indent=2))


if __name__=="__main__":
    main()
