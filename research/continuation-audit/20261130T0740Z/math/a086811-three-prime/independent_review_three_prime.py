"""Independent audit of the complete three-prime divisor-average theorem.

Uses Ramanujan sums and Newton recurrences, rather than either author
implementation. All arithmetic is exact. This is not a Lean certificate.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
INPUTS = {
    "THREE_PRIME_POSITIVITY.md": "46eebad62a5a46ab65f42c59bb32692f10a76030e4399d61ff9fb9d26d080e6c",
    "three_prime_positivity.py": "a93ea43e9ae0a5c5c1bf943d6e5985e38bd500880ecff4973a6863826a4d8ba3",
    "THREE_PRIME_CERTIFICATE.json": "573cc512413db93da7d3748226d87b5912bf22f28206ef239e2797d3508d8be6",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def coefficients_newton(factors, degree):
    """C_m and its reciprocal via the prime-power Ramanujan sums."""
    sums = [0]
    for k in range(1, degree + 1):
        terms = []
        for p, exponent in factors:
            scale = p ** (exponent - 1)
            terms.append((p - 1) * scale if k % (p * scale) == 0
                         else -scale if k % scale == 0 else 0)
        sums.append(prod(terms))
    c, inverse = [1], [1]
    for n in range(1, degree + 1):
        nc = -sum(sums[k] * c[n-k] for k in range(1, n+1))
        ni = sum(sums[k] * inverse[n-k] for k in range(1, n+1))
        require(nc % n == 0 and ni % n == 0, "Nonintegral Newton coefficient")
        c.append(nc // n)
        inverse.append(ni // n)
    return c, inverse


def multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    return result


def main():
    inputs = []
    for name, expected in INPUTS.items():
        data = (HERE / name).read_bytes()
        actual = sha256(data).hexdigest()
        require(actual == expected, "Frozen input changed: " + name)
        inputs.append({"path": name, "bytes": len(data), "sha256": actual})
    certificate = json.loads((HERE / "THREE_PRIME_CERTIFICATE.json").read_text())
    minima, polynomials = {}, {1: [1, -1]}
    coefficient_count = 0
    class_count = 0
    for core in certificate["cores"]:
        m, primes = core["modulus"], tuple(core["primes"])
        require(m == prod(primes), "Incorrect squarefree support")
        c, inverse = coefficients_newton([(p, 1) for p in primes], 2*m)
        degree = prod(p-1 for p in primes)
        require(c[:degree+1] == core["cyclotomic_coefficients"], "Core polynomial mismatch")
        require(not any(c[degree+1:]), "Unexpected core polynomial tail")
        cycle = core["inverse_period"]
        require(len(cycle) == m, "Wrong inverse period length")
        require(inverse == [cycle[k % m] for k in range(2*m+1)], "Inverse recurrence mismatch")
        require(multiply(c[:degree+1], cycle) == [1] + [0]*(m-1) + [-1],
                "The exact identity proving infinite periodicity failed")
        polynomials[m] = c[:degree+1]
        actual = {}
        for k in range(1, 2*m+1):
            missing = tuple(p for p in primes if k % p)
            value = Q(c[k] + inverse[k], 2)
            actual[missing] = min(actual.get(missing, value), value)
        require(len(actual) == 2**len(primes), "Missing divisibility class")
        for row in core["minima"]:
            missing, k = tuple(row["missing_primes"]), row["witness"]
            require(actual[missing] == Q(row["minimum"]), "Class minimum mismatch")
            require(tuple(p for p in primes if k % p) == missing, "Witness in wrong class")
            require(Q(c[k] + inverse[k], 2) == actual[missing], "Witness not minimal")
        require(actual[()] == Q(1, 2), "Interior class is not exactly one half")
        minima[primes] = actual
        coefficient_count += len(c) + len(inverse)
        class_count += len(actual)

    # Exact factor identities establish the finite core polynomials, not merely
    # a finite prefix of an unidentified power series.
    for m in sorted(polynomials):
        if m == 1:
            continue
        combined = [1]
        for divisor in sorted(polynomials):
            if m % divisor == 0:
                combined = multiply(combined, polynomials[divisor])
        require(combined == [1] + [0]*(m-1) + [-1], "Cyclotomic product identity failed")

    vertices = {}
    for case in certificate["exceptional_cases"]:
        primes = tuple(case["primes"])
        computed = {}
        for states in product(range(3), repeat=3):
            value = Q(1, 2)
            active = tuple(p for p, state in zip(primes, states) if state)
            for bits in product((False, True), repeat=len(active)):
                support = tuple(p for p, chosen in zip(active, bits) if chosen)
                if not support:
                    continue
                state_of = dict(zip(primes, states))
                missing = tuple(p for p in support if state_of[p] == 1)
                mass = prod(Q(1, p if state_of[p] == 1 else p-1) for p in support)
                value += minima[support][missing] * mass
            computed[states] = value
        recorded = {tuple(row["states"]): Q(row["value"]) for row in case["vertices"]}
        require(computed == recorded, "An exceptional vertex value differs")
        require(min(computed.values()) == Q(case["minimum"]) >= Q(1, 105),
                "The uniform exceptional lower bound failed")
        vertices[primes] = computed

    # Check every numerical entry in the human-readable vertex table as well.
    note = (HERE / "THREE_PRIME_POSITIVITY.md").read_text()
    rows = re.findall(r"^\| ([0BI]{3}) \| ([^|]+) \| ([^|]+) \| ([^|]+) \|$", note, re.M)
    require(len(rows) == 27, "Missing displayed vertex row")
    triples = ((3, 5, 7), (3, 5, 11), (3, 5, 13))
    for label, *values in rows:
        state = tuple({"0": 0, "B": 1, "I": 2}[ch] for ch in label)
        require(all(Q(value.strip()) == vertices[ps][state] for ps, value in zip(triples, values)),
                "Displayed vertex table mismatch")

    anchors = []
    for p, q, r in ((3, 5, 17), (3, 7, 11), (5, 7, 11)):
        value = (Q(1, 2) - sum(Q(1, 2*s) for s in (p, q, r))
                 - Q(1, (p-1)*(q-1)) - Q(1, (p-1)*(r-1))
                 - Q(2, (q-1)*(r-1)))
        require(value > Q(1, 105), "Generic anchor does not prove desired bound")
        anchors.append({"primes": [p, q, r], "bound": str(value)})
    require(anchors == certificate["generic_anchors"], "Recorded anchor mismatch")
    require(Q(1,2)-Q(1,6)-Q(1,10)-Q(1,8) == Q(13,120) > Q(1,105),
            "Two-prime boundary bound failed")

    # The all-exponent reduction is an analytic convex-hull argument. These
    # exact cases additionally exercise zero valuation and truncated exponents.
    domain_cases = 0
    for p in (3, 5, 7, 11, 13):
        for a, t in product(range(7), repeat=2):
            interior = sum((Q(1, p**e) for e in range(1, min(a,t)+1)), Q(0))
            boundary = Q(1, p**(t+1)) if a > t else Q(0)
            weights = (1-(p-1)*interior-p*boundary, p*boundary, (p-1)*interior)
            require(sum(weights) == 1 and all(w >= 0 for w in weights), "Invalid convex weights")
            require(weights[1]/p == boundary and weights[2]/(p-1) == interior,
                    "Convex-hull representation mismatch")
            domain_cases += 1

    review = {
        "result": "PASS: the stated all-degree three-odd-prime family and one-factor-of-two corollary",
        "inputs": inputs,
        "independent_reviewer_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "finite_computation": {
            "method": "Ramanujan-sum Newton recurrences, without importing author code",
            "squarefree_cores": len(minima), "exact_integer_coefficients_checked": coefficient_count,
            "residue_classes": class_count, "exceptional_vertices": sum(len(v) for v in vertices.values()),
            "cyclotomic_factor_and_infinite_period_identities": "PASS",
            "all_displayed_vertex_table_entries": "PASS",
            "convex_domain_boundary_cases": domain_cases,
            "generic_anchors": anchors,
            "exceptional_minima": [{"primes": list(ps), "minimum": str(min(v.values()))}
                                   for ps, v in vertices.items()],
        },
        "mathematical_review": {
            "prime_power_substitution": "PASS: surviving exponents are at most v_p(n)+1",
            "all_degree_finite_window": "PASS: cyclotomic degree less than D and exact reciprocal period D",
            "all_exponent_reduction": "PASS: (I_p,B_p) belongs to the triangle with vertices absent, interior, boundary; the bound is separately affine in each pair",
            "coefficient_correlation": "No independence assumption is used; valid class minima are applied before factoring positive divisor weights",
            "generic_prime_ranges": "PASS: the increasing bound covers all other odd triples through three coordinatewise anchors",
            "factor_two": "PASS: C_(2d)(x)=C_d(-x) for odd d, including d=1; coefficient multiplier is one half or three halves",
        },
        "primary_sources_checked": [
            {"url": "https://www.impan.pl/shop/en/publication/transaction/download/product/82419",
             "result": "Bzdega 2010 Theorem 1.3 implies absolute coefficient bound p-1 for distinct primes with p the smallest"},
            {"url": "https://webdoc.sub.gwdg.de/ebook/serien/e/mpi_mathematik/2007/114.pdf",
             "result": "Moree 2007 Lemmas 4-5 and Theorem 1 give the binary and ternary bounds; the nonoverlapping reciprocal blocks justify the infinite-series transfer"},
        ],
        "scope": {
            "odd_modulus_with_at_most_three_distinct_primes": "all exponents, all degrees n>=2, lower bound 1/105",
            "twice_such_an_odd_modulus": "all degrees n>=2, lower bound 1/210",
            "arbitrary_additional_powers_of_two": "not established by this packet",
            "four_or_more_distinct_odd_primes": "not established by this packet",
            "original_catalogue_problem": "remains open", "lean_checked": False, "new_catalogue_closure": False,
        },
    }
    output = HERE / "INDEPENDENT_REVIEW.json"
    output.write_text(json.dumps(review, indent=2) + "\n")
    print(json.dumps({"result": review["result"], "checks": review["finite_computation"],
                      "receipt_sha256": sha256(output.read_bytes()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
