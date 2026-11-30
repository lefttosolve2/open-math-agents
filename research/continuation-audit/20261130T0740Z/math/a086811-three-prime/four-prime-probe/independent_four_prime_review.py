"""Independent exact review of the fixed-first-three four-prime family.

No author code or external package is imported. Small cyclotomic cores use
divisor-sum Ramanujan/Newton arithmetic. Each large core uses exact integer
polynomial division and a finite cofactor factorization, so no quadratic
Newton recurrence is run at the large modulus. Run from any directory.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
AUTHOR_INPUTS = {
    "FOUR_PRIME_FAMILY.md": "cf2f0aa06e84d2764ae03644cc63becd98128aea90cedd98e49d77fe316bd378",
    "probe_four_prime.py": "907913dd50776e046da048761f5f64e6ece651286e386be9f44c49c36e7fdd65",
    "FOUR_PRIME_CERTIFICATE.json": "cd53e75c0b129a2272be096829d6a963b78281fb67935fae42ceaa199c6979d2",
}
AUTHOR_DEPENDENCIES = {
    "three_prime_positivity.py": "a93ea43e9ae0a5c5c1bf943d6e5985e38bd500880ecff4973a6863826a4d8ba3",
    "THREE_PRIME_CERTIFICATE.json": "573cc512413db93da7d3748226d87b5912bf22f28206ef239e2797d3508d8be6",
    "THREE_PRIME_POSITIVITY.md": "46eebad62a5a46ab65f42c59bb32692f10a76030e4399d61ff9fb9d26d080e6c",
}
PARENT_REVIEW = "990cbe776fb9a4fdf83b80777f7d65a1bbaaaa195a1cc0fc68f14483b400a1dd"
DELTA = Q(29, 163520)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def binding(path, base):
    data = path.read_bytes()
    return {"path": str(path.relative_to(base)), "bytes": len(data),
            "sha256": sha256(data).hexdigest()}


def bind_inputs(base, expected):
    rows = []
    for name, digest in expected.items():
        row = binding(base / name, base)
        require(row["sha256"] == digest, "Frozen input changed: " + name)
        rows.append(row)
    return rows


def is_prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n)+1))


def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


def prime_support(n):
    return [p for p in range(2, n+1) if n % p == 0 and is_prime(p)]


def multiply_small(poly, small, spacing=1):
    result = [0] * (len(poly) + (len(small)-1)*spacing)
    for j, b in enumerate(small):
        if b:
            offset = j*spacing
            for i, a in enumerate(poly):
                if a:
                    result[i+offset] += a*b
    return result


def small_cores():
    """Reconstruct the eight divisors of 105 without parent coefficient data."""
    cores = {}
    for modulus in divisors(105):
        ps = prime_support(modulus)
        degree = prod(p-1 for p in ps) if ps else 1
        sums = [0]*(degree+1)
        for d in divisors(modulus):
            # Every modulus here is squarefree, hence mu(modulus/d) has
            # this direct parity formula.
            charge = d * (-1)**len(prime_support(modulus//d))
            for k in range(d, degree+1, d):
                sums[k] += charge
        c = [1]
        for n in range(1, degree+1):
            numerator = -sum(sums[k]*c[n-k] for k in range(1, n+1))
            require(numerator % n == 0, "Nonintegral small Newton recurrence")
            c.append(numerator//n)
        cofactor = [1]
        for n in range(1, modulus-degree+1):
            cofactor.append(-sum(c[j]*cofactor[n-j] for j in range(1, min(n, degree)+1)))
        target = [1]+[0]*(modulus-1)+[-1]
        require(multiply_small(cofactor, c) == target, "Small reciprocal cofactor identity failed")
        cores[modulus] = {"modulus": modulus, "primes": ps, "c": c,
                          "q": cofactor, "period": cofactor+[0]*(modulus-len(cofactor))}
        factored = [1]
        for d in divisors(modulus):
            factored = multiply_small(factored, cores[d]["c"])
        require(factored == target, "Small cyclotomic factor identity failed")
    return cores


def extend_core(base, r):
    """Divide C_D(x^r) exactly by small C_D; factor the full reciprocal."""
    d, c, q = base["modulus"], base["c"], base["q"]
    phi = len(c)-1
    degree = phi*(r-1)
    numerator = [0]*(phi*r+1)
    for j, value in enumerate(c):
        numerator[j*r] = value
    quotient = []
    nonzero = [(j, a) for j, a in enumerate(c) if j and a]
    for n in range(degree+1):
        quotient.append(numerator[n]-sum(a*quotient[n-j] for j, a in nonzero if j <= n))
    require(multiply_small(quotient, c) == numerator, "Large exact cyclotomic division failed")
    require(quotient[0] == quotient[-1] == 1, "Large cyclotomic normalization or degree failed")
    # The already checked identities C_D Q_D=1-x^D and
    # quotient*C_D=C_D(x^r) imply
    # quotient * [C_D(x) Q_D(x^r)] = 1-x^(Dr).
    # Thus this finite factorization proves every inverse coefficient,
    # without a dense multiplication of the two large polynomials.
    cofactor = multiply_small(c, q, spacing=r)
    modulus = d*r
    require(len(cofactor) == modulus-degree+1 <= modulus, "Wrong reciprocal cofactor degree")
    return {"modulus": modulus, "primes": base["primes"]+[r], "c": quotient,
            "q": cofactor, "period": cofactor+[0]*(modulus-len(cofactor))}


def core_digest(core):
    payload = json.dumps({"cyclotomic_coefficients": core["c"],
                          "inverse_period": core["period"]},
                         separators=(",", ":"), sort_keys=True).encode()
    return sha256(payload).hexdigest()


def class_minima(core):
    modulus, ps, c, cycle = (core[k] for k in ("modulus", "primes", "c", "period"))
    values = {}
    for n in range(1, 2*modulus+1):
        missing = tuple(p for p in ps if n % p)
        twice = (c[n] if n < len(c) else 0)+cycle[n % modulus]
        candidate = (twice, n)
        if missing not in values or candidate < values[missing]:
            values[missing] = candidate
    require(len(values) == 2**len(ps), "Missing divisibility class")
    return values


def full_coprime_average(cores, modulus):
    """Accumulate entire coefficient arrays before taking the coprime minimum."""
    limit = 2*modulus
    numerators = [modulus]*(limit+1)
    numerators[0] = 2*modulus
    numerators[1] = 0  # The complete d=1 coefficient is zero at degree 1.
    for core in cores.values():
        d, c, period = core["modulus"], core["c"], core["period"]
        weight = modulus//d
        for n, a in enumerate(c):
            if a:
                numerators[n] += weight*a
        for residue, b in enumerate(period):
            if b:
                contribution = weight*b
                for n in range(residue, limit+1, d):
                    numerators[n] += contribution
    require(numerators[1] == 0, "Direct degree-1 cancellation failed")
    values = [(numerators[n], n) for n in range(2, limit+1) if gcd(n, modulus) == 1]
    minimum, witness = min(values)
    return Q(minimum, 2*modulus), witness, len(values)


def verify_case(row, bases):
    r = row["r"]
    primes = (3, 5, 7, r)
    require(row["support"] == list(primes), "Wrong four-prime support")
    cores = {d: core for d, core in bases.items() if d > 1}
    for d, base in bases.items():
        cores[d*r] = extend_core(base, r)
    require(len(cores) == 15, "Wrong divisor support count")
    records = {c["modulus"]: c for c in row["core_arrays"]}
    require(len(row["core_arrays"]) == len(records) == 15 and set(records) == set(cores),
            "Missing or duplicate core-array digest")
    for modulus, core in cores.items():
        record = records[modulus]
        require(record["primes"] == core["primes"] and record["degree"] == len(core["c"])-1,
                "Core support or degree differs")
        require(record["arrays_sha256"] == core_digest(core), "Independently reconstructed arrays differ")
    actual = {(c["core"], tuple(c["missing_primes"])): c for c in row["classes"]}
    require(len(row["classes"]) == len(actual) == 80, "Wrong class inventory")
    bounds = {}
    for d, core in cores.items():
        for missing, (twice, witness) in class_minima(core).items():
            require((d, missing) in actual, "Missing class record")
            record = actual[d, missing]
            minimum = Q(twice, 2)
            require(Q(record["minimum"]) == minimum and record["witness"] == witness,
                    "Independent class minimum or first witness differs")
            bounds[d, missing] = minimum
    actual_vertices = {tuple(v["states"]): Q(v["value"]) for v in row["vertices"]}
    require(len(row["vertices"]) == len(actual_vertices) == 81
            and set(actual_vertices) == set(product(range(3), repeat=4)), "Wrong vertex inventory")
    vertices = {}
    for states in product(range(3), repeat=4):
        value = Q(1, 2)
        for mask in range(1, 16):
            indices = [i for i in range(4) if mask >> i & 1]
            if any(states[i] == 0 for i in indices):
                continue
            d = prod(primes[i] for i in indices)
            missing = tuple(primes[i] for i in indices if states[i] == 1)
            weight = prod(Q(1, primes[i] if states[i] == 1 else primes[i]-1) for i in indices)
            value += bounds[d, missing]*weight
        require(actual_vertices[states] == value, "Independent vertex differs")
        vertices[states] = value
    boundary = vertices[1, 1, 1, 1]
    other_minimum = min(value for states, value in vertices.items() if states != (1, 1, 1, 1))
    require(other_minimum == Q(row["other_vertex_minimum"]) > 0
            and boundary == Q(row["all_boundary_vertex"]), "Other-vertex or boundary minimum differs")
    restrictions = []
    for i, p in enumerate(primes):
        states = tuple(2 if i == j else 1 for j in range(4))
        interior = vertices[states]
        restricted = boundary/p+(1-Q(1, p))*interior
        require(restricted > 0, "Restricted endpoint is not positive")
        restrictions.append({"prime": p, "interior_vertex": str(interior), "restricted_vertex": str(restricted)})
    require(row["restricted_vertices"] == restrictions, "Restricted endpoint certificate differs")
    modulus = prod(primes)
    coupled, witness, count = full_coprime_average(cores, modulus)
    require(count == 2*prod(p-1 for p in primes)-1, "Wrong correlated coefficient count")
    require(row["coupled_coprime"] == {"minimum": str(coupled), "witness": witness,
                                       "finite_window": [2, 2*modulus], "candidate_count": count},
            "Independent correlated minimum, witness, or count differs")
    repaired = min(other_minimum, coupled, *(Q(v["restricted_vertex"]) for v in restrictions))
    require(repaired == Q(row["repaired_lower_bound"]) > DELTA and row["pass"] is True,
            "Repaired four-prime bound differs or fails")
    comparisons = sum(2*(2*d+1) for d in cores if d % r == 0)
    require(row["new_core_coefficient_comparisons"] == comparisons, "Reported author comparison count differs")
    return {"r": r, "all_boundary_vertex": str(boundary), "other_vertex_minimum": str(other_minimum),
            "restricted_minimum": str(min(Q(v["restricted_vertex"]) for v in restrictions)),
            "coupled_minimum": str(coupled), "coupled_witness": witness,
            "coupled_candidate_count": count, "repaired_lower_bound": str(repaired),
            "reported_author_array_comparisons": comparisons}


def main():
    inputs = bind_inputs(HERE, AUTHOR_INPUTS)
    dependencies = bind_inputs(BASE, AUTHOR_DEPENDENCIES)
    parent_review = binding(BASE / "INDEPENDENT_REVIEW.json", BASE)
    require(parent_review["sha256"] == PARENT_REVIEW, "Parent proof review receipt changed")
    certificate = json.loads((HERE / "FOUR_PRIME_CERTIFICATE.json").read_text())
    require(certificate["dependency_sha256"] == AUTHOR_DEPENDENCIES, "Author dependency list differs")
    primes = [p for p in range(8, 293) if is_prime(p)]
    require(len(primes) == 57 and max(primes) == 283 and [r["r"] for r in certificate["cases"]] == primes,
            "Finite fourth-prime list is incomplete or duplicated")
    bases = small_cores()
    height = max(map(abs, bases[105]["period"]))
    norm = sum(map(abs, bases[105]["c"]))
    require(height == certificate["core105_inverse_height"] == 1
            and norm == certificate["core105_polynomial_l1_norm"] == 35,
            "Core 105 quaternary height data differ")
    budget = (Q(1, 2)+Q(1, 2)+Q(1, 4)+Q(1, 6)
              +Q(2, 2*4)+Q(2, 2*6)+Q(4, 4*6)+Q(norm*height, 2*4*6))
    require(budget == Q(131, 48), "Added-prime absolute budget differs")
    require(Q(1, 105)-budget/(293-1) == Q(certificate["large_r_lower_bound"]) == DELTA,
            "Analytical large-prime bound differs")
    require(certificate["large_r_condition"] == "r>=293 prime"
            and certificate["generic_added_prime_budget"] == "131/[48(r-1)]", "Large-prime scope differs")
    rows = []
    for i, row in enumerate(certificate["cases"], 1):
        rows.append(verify_case(row, bases))
        if i % 10 == 0 or i == len(primes):
            print(f"Independently verified {i}/{len(primes)} fourth primes; latest r={row['r']}.", flush=True)
    other = min(Q(row["other_vertex_minimum"]) for row in rows)
    restricted = min(Q(row["restricted_minimum"]) for row in rows)
    coupled = min(Q(row["coupled_minimum"]) for row in rows)
    finite_minimum = min(Q(row["repaired_lower_bound"]) for row in rows)
    require((other, restricted, coupled) == (Q(5, 528), Q(59, 25410), Q(16, 77)),
            "Aggregate finite bounds differ")
    require(certificate["aggregate_finite_bounds"] == {
        "non_all_boundary_vertices": str(other), "restricted_all_boundary_vertices": str(restricted),
        "correlated_coprime_coefficients": str(coupled)}, "Reported aggregate bounds differ")
    require(finite_minimum == Q(certificate["finite_minimum"]) == Q(59, 25410) > DELTA,
            "Finite minimum or comparison with analytical bound differs")
    require(certificate["finite_r_cases"] == 57 and certificate["all_finite_cases_pass"] is True,
            "Final finite status differs")
    expected_checks = {
        "finite_cores_with_repetitions": 57*15, "distinct_squarefree_cores": 7+57*8,
        "new_core_coefficient_comparisons": sum(row["reported_author_array_comparisons"] for row in rows),
        "class_minima_with_repetitions": 57*80, "vertices": 57*81,
        "coupled_coprime_coefficients": sum(row["coupled_candidate_count"] for row in rows),
        "largest_squarefree_core": 105*283, "largest_degree_window_endpoint": 2*105*283,
        "all_other_vertices_positive": True, "all_valuation_restrictions_and_coupled_minima_positive": True,
    }
    require(certificate["checks"] == expected_checks, "Certificate aggregate inventory differs")
    require(expected_checks["new_core_coefficient_comparisons"] == 6118032
            and expected_checks["coupled_coprime_coefficients"] == 759111, "Independent count differs")
    first = certificate["cases"][0]
    require([Q(v["restricted_vertex"]) for v in first["restricted_vertices"]]
            == [Q(1297, 6930), Q(113, 1155), Q(79, 1617), Q(59, 25410)],
            "Displayed r=11 restricted values differ")
    require(first["coupled_coprime"]["witness"] == 1156 and Q(first["coupled_coprime"]["minimum"]) == coupled,
            "Displayed coupled minimizer differs")
    result = {
        "result": "PASS: independent arithmetic and analytical review of the fixed-first-three four-prime family",
        "inputs": inputs, "author_dependencies": dependencies, "parent_review_receipt": parent_review,
        "independent_reviewer_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "methods": [
            "No author code, author coefficient arrays, or external packages imported.",
            "The eight divisors of 105 are independently built by divisor-sum Ramanujan/Newton recurrences and exact product identities.",
            "Each large core is obtained by exact integer division C_D(x^r)/C_D(x), verified by multiplication by the small denominator.",
            "The complete reciprocal period is proved by Q_Dr=C_D(x) Q_D(x^r), together with the checked small cofactor and quotient identities.",
            "Every published core-array digest is matched by independently reconstructed full polynomial and period arrays.",
            "All class minima and first witnesses, all vertices, all restricted endpoints, and every correlated coprime coefficient are recomputed.",
            "The historical exploratory FOUR_PRIME_PROBE.json is not read or used.",
        ],
        "independent_inventory": {
            "small_base_cores_including_1": 8, "small_exact_product_checks": 16,
            "large_exact_quotient_checks": 456, "large_factored_reciprocal_period_proofs": 456,
            "distinct_nontrivial_cores": 463, "core_array_hashes_with_repetitions": 855,
            "class_minima": 4560, "vertices": 4617, "restricted_endpoints": 228,
            "correlated_coprime_coefficients": 759111, "largest_core": 29715,
            "largest_complete_window_endpoint": 59430,
        },
        "certificate_inventory": expected_checks, "finite_case_results": rows,
        "aggregate_finite_bounds": {"non_all_boundary_vertices": str(other),
                                    "restricted_endpoints": str(restricted), "correlated_coprime_coefficients": str(coupled)},
        "core105_inverse_height": height, "core105_polynomial_l1_norm": norm,
        "added_prime_budget_numerator": str(budget), "uniform_odd_lower_bound": str(DELTA),
        "one_factor2_lower_bound": str(DELTA/2),
        "analytical_review": {
            "quaternary_height_bound": "PASS: both C_105(x^r)/C_105(x) and its reciprocal have coefficient height at most l1(C_105)*H(C_105^-1)=35.",
            "large_prime_tail": "PASS: geometric divisor masses give 131/[48(r-1)], and the difference from 1/105 increases with r; r>=293 gives the stated constant.",
            "finite_prime_partition": "PASS: exact primality checks cover every prime 7<r<293, with 57 cases and largest r=283.",
            "all_degree_window": "PASS: the polynomial prefix has degree below D, and translation by D preserves the inverse coefficient and divisibility class; 1..2D is complete.",
            "all_exponents": "PASS: prime-power substitution gives the interior/boundary classes, and their masses lie on the stated affine segments, including absent exponents.",
            "exceptional_vertex_repair": "PASS: an absent boundary excludes BBBB; a positive valuation restricts x_p<=1/p; all zero valuations reduce to the exact correlated squarefree sum.",
            "degree1_edge": "PASS: d=1 contributes 1/2 only for n>=2; the correlated minimum excludes n=1 and directly verifies its separate zero coefficient.",
            "one_factor2": "PASS: s_2M(n)=(1+(-1)^n/2)s_M(n) for odd M, so the worst multiplier is 1/2.",
        },
        "scope": {
            "claim": "Every prime r>7, a,b,c,d>=0, and n>=2: s_(3^a 5^b 7^c r^d)(n)>=29/163520; one additional factor 2 gives 29/327040.",
            "external_height_bounds": "The same reviewed binary and ternary height results as the frozen parent; the quaternary bound is proved here from exact small-core data.",
            "arbitrary_additional_powers_of_2": False, "arbitrary_first_three_odd_primes": False,
            "lean_checked": False, "unrestricted_catalogue_sign_problem_closed": False,
        },
    }
    output = HERE / "INDEPENDENT_REVIEW.json"
    output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"result": result["result"], "inventory": result["independent_inventory"],
                      "uniform_odd_lower_bound": str(DELTA), "receipt": binding(output, HERE)}, indent=2))


if __name__ == "__main__":
    main()
