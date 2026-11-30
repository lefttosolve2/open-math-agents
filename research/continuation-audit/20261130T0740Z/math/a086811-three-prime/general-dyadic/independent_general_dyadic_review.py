"""Independent exact arithmetic audit of the all-three-odd-primes extension.

No author implementation is imported. The separately frozen independent
dyadic reviewer supplies divisor-sum Ramanujan/Newton arithmetic and direct
sums over actual powers-of-2 divisors. Paths are relative to this script;
run from any directory with only the Python standard library installed.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import isqrt, prod
from pathlib import Path
import importlib.util
import json
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
BASE = HERE.parent
AUTHOR_INPUTS = {
    "GENERAL_DYADIC_POSITIVITY.md": "5900c1e3f1579c307604be52d55c94716cdd90a2c1807f00c9438f569c01f8e0",
    "general_dyadic.py": "c99c8efd78f3d0b15369528139b59a6c3c120cf74c2393272634475add331bd3",
    "GENERAL_DYADIC_CERTIFICATE.json": "b743d4af16254c216f591476561cc6a3413bbb570d1a1e4ecc025030a51eabc8",
}
REVIEW_DEPENDENCIES = {
    "INDEPENDENT_REVIEW.json": "990cbe776fb9a4fdf83b80777f7d65a1bbaaaa195a1cc0fc68f14483b400a1dd",
    "dyadic-extension/independent_dyadic_review.py": "94196137b8f0b2c655b27ceb460a8880e4a60190d4ae90b3c5246bd118257f19",
    "dyadic-extension/INDEPENDENT_REVIEW.json": "edea43379eec9c8866be11e395cda6d0d6e0314456d613e91df59fb540387f59",
}
AUTHOR_DEPENDENCIES = {
    "three_prime_positivity.py": "a93ea43e9ae0a5c5c1bf943d6e5985e38bd500880ecff4973a6863826a4d8ba3",
    "THREE_PRIME_CERTIFICATE.json": "573cc512413db93da7d3748226d87b5912bf22f28206ef239e2797d3508d8be6",
    "THREE_PRIME_POSITIVITY.md": "46eebad62a5a46ab65f42c59bb32692f10a76030e4399d61ff9fb9d26d080e6c",
    "dyadic-extension/dyadic_extension.py": "e44791b5b38a2815c0faa16235a63be052530d8e959c1e4eed989c35523d4d14",
    "dyadic-extension/DYADIC_CERTIFICATE.json": "83d522de542c33278123528845b0673a72d726584da6550dc2211c628abd62d0",
    "dyadic-extension/DYADIC_EXTENSION.md": "2710dcaf70ea9efde143f1f079959237ddf40eeea8f560632891b03fbc89a920",
}
DELTA = Q(1, 153720)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def binding(path, relative_to):
    data = path.read_bytes()
    return {"path": str(path.relative_to(relative_to)), "bytes": len(data),
            "sha256": sha256(data).hexdigest()}


def bind_inputs(base, expected):
    rows = []
    for name, digest in expected.items():
        row = binding(base / name, base)
        require(row["sha256"] == digest, "Frozen input changed: " + name)
        rows.append(row)
    return rows


def is_prime(n):
    return n >= 2 and not any(n % d == 0 for d in range(2, isqrt(n) + 1))


def expected_supports():
    primes_below_61 = [n for n in range(3, 61, 2) if is_prime(n)]
    return ([(3, 5, r) for r in primes_below_61 if 5 < r < 23]
            + [(3, 7, r) for r in primes_below_61 if 7 < r < 61]
            + [(3, 11, 13)])


def lower_upper(ps):
    p, q, r = ps
    mixed = (Q(1, (p-1)*(q-1)) + Q(1, (p-1)*(r-1))
             + Q(2, (q-1)*(r-1)))
    lower = Q(1, 2) - sum((Q(1, 2*v) for v in ps), Q(0)) - mixed
    upper = Q(1, 2) + sum((Q(1, 2*(v-1)) for v in ps), Q(0)) + mixed
    return lower, upper


def validate_inventory(finite, supports):
    require(finite["supports"] == [list(ps) for ps in supports],
            "Finite support list differs from the prime ranges")
    cases = finite["cases"]
    expected_cases = [(ps, t) for ps in supports for t in range(1, 6)]
    require([(tuple(c["primes"]), c["two_valuation"]) for c in cases] == expected_cases,
            "Missing, duplicated, or reordered valuation case")
    for case in cases:
        classes = {(mask, missing) for mask in range(1, 8)
                   for missing in range(8) if missing & mask == missing}
        actual = [(r["support_mask"], r["missing_mask"]) for r in case["class_minima"]]
        require(len(actual) == 26 and set(actual) == classes,
                "Missing or duplicate divisibility class")
        actual_vertices = [tuple(row["states"]) for row in case["vertices"]]
        require(len(actual_vertices) == 27 and set(actual_vertices) == set(product(range(3), repeat=3)),
                "Missing or duplicate raw vertex")
        for row in case["vertices"]:
            require(len(row["terms"]) == len({r["core"] for r in row["terms"]}),
                    "Duplicate vertex contribution")


def verify_cores(engine, finite, supports):
    expected = {prod(p for i, p in enumerate(ps) if mask >> i & 1)
                for ps in supports for mask in range(1, 8)}
    require([c["modulus"] for c in finite["cores"]] == sorted(expected),
            "Core inventory differs from the support subsets")
    for core in finite["cores"]:
        modulus = core["modulus"]
        c, inverse_cycle = engine.cores[modulus]
        require(core["cyclotomic_coefficients"] == c, "Independent core polynomial differs")
        require(core["inverse_period"] == inverse_cycle, "Independent reciprocal period differs")
        ps = [p for p in range(3, modulus + 1, 2) if modulus % p == 0 and is_prime(p)]
        require(core["primes"] == ps and core["degree"] == prod(p-1 for p in ps) == len(c)-1,
                "Core prime support or degree differs")
    return {"odd_cores": len(expected), "largest_core": max(expected),
            "largest_odd_window_endpoint": 3*max(expected),
            "even_and_odd_cores_constructed": len(engine.cores),
            "exact_polynomial_and_reciprocal_identities": 2*len(engine.cores)}


def verify_anchors(certificate):
    targets = {(5, 7, 11): Q(2221, 36960), (3, 7, 61): DELTA,
               (3, 11, 17): Q(947, 59840)}
    actual = certificate["generic_anchors"]
    require([tuple(r["primes"]) for r in actual] == list(targets), "Wrong anchor list")
    for row in actual:
        ps = tuple(row["primes"])
        lower, upper = lower_upper(ps)
        critical = Q(3, 2)*lower - upper/4
        require(lower > 0 and critical == targets[ps] >= DELTA, "Generic anchor bound failed")
        require((Q(row["odd_lower_L"]), Q(row["odd_upper_U"]), Q(row["critical_B"]))
                == (lower, upper, critical), "Generic anchor arithmetic differs")
    return actual


def verify_two_prime_base(certificate, vertices, finite):
    record = certificate["large_r_after_3_5_base"]
    cases = record["finite_cases"]
    targets = [Q(3, 20), Q(23, 60), Q(209, 480), Q(59, 120), Q(95, 192)]
    require([c["two_valuation"] for c in cases] == list(range(1, 6)), "Wrong base valuations")
    for case, target in zip(cases, targets):
        t = case["two_valuation"]
        rows = case["vertices"]
        require(len(rows) == 9 and {tuple(row["states_3_5"]) for row in rows}
                == set(product(range(3), repeat=2)), "Wrong two-prime vertex inventory")
        source = next(c for c in finite["cases"] if c["primes"] == [3, 5, 7] and c["two_valuation"] == t)
        for row in rows:
            states = (*row["states_3_5"], 0)
            require(Q(row["value"]) == vertices[(3, 5, 7), t][states], "Two-prime vertex differs")
            original = next(r for r in source["vertices"] if tuple(r["states"]) == states)
            require(row["terms"] == original["terms"], "Two-prime term decomposition differs")
        require(min(Q(r["value"]) for r in rows) == Q(case["minimum"]) == target,
                "Two-prime case minimum differs")
    lower = Q(1, 2) - Q(1, 6) - Q(1, 10) - Q(1, 8)
    upper = Q(1, 2) + Q(1, 4) + Q(1, 8) + Q(1, 8)
    tail = (2-Q(1, 64))*lower - upper/128
    budget = Q(1, 2) + Q(1, 2) + Q(1, 4) + Q(2, 8)
    large_r = Q(3, 20) - 2*budget/22
    expected = {"odd_lower_bound": lower, "odd_upper_bound": upper,
                "tail_at_two_valuation6": tail, "added_r_budget_numerator": budget,
                "critical_uniform_lower_bound": Q(3, 20), "large_r_uniform_lower_bound": large_r}
    for name, value in expected.items():
        require(Q(record[name]) == value, "Two-prime or added-prime arithmetic differs: " + name)
    require(lower == Q(13, 120) and upper == 1 and tail == Q(1591, 7680) > Q(3, 20),
            "Two-prime infinite-tail bound failed")
    require(budget == Q(3, 2) and large_r == Q(3, 220) > DELTA,
            "Added-prime absolute budget failed")
    require(record["dyadic_absolute_weight_strict_upper_bound"] == 2
            and record["large_r_condition"] == "r>=23 prime", "Added-prime range differs")
    return {"vertices": 45, "finite_minima": [str(x) for x in targets],
            "odd_lower_bound": str(lower), "odd_upper_bound": str(upper),
            "tail_at_t6": str(tail), "added_prime_budget_numerator": str(budget),
            "large_r_lower_bound": str(large_r)}


def verify_displayed_tables(note, repaired, anchors):
    lines = [line for line in note.splitlines() if re.match(r"^\| \(\d+,\d+,\d+\) \|", line)]
    finite_rows = [line for line in lines if len(line.split("|")) == 8]
    anchor_rows = [line for line in lines if len(line.split("|")) == 6]
    require(len(finite_rows) == 19 and len(anchor_rows) == 3, "Missing displayed numerical table")
    displayed_supports = []
    for line in finite_rows:
        cells = [s.strip() for s in line.split("|")[1:-1]]
        ps = tuple(map(int, cells[0][1:-1].split(",")))
        displayed_supports.append(ps)
        for t, cell in enumerate(cells[1:], 1):
            match = re.fullmatch(r"(-?\d+(?:/\d+)?)(?: after repair)?", cell)
            require(match is not None and Q(match.group(1)) == repaired[ps, t],
                    "Displayed finite minimum differs")
    require(len(set(displayed_supports)) == 19, "Duplicated displayed support")
    for line, row in zip(anchor_rows, anchors):
        cells = [s.strip() for s in line.split("|")[1:-1]]
        require(tuple(map(int, cells[0][1:-1].split(","))) == tuple(row["primes"]),
                "Displayed anchor support differs")
        require([Q(x) for x in cells[1:]] == [Q(row[k]) for k in ("odd_lower_L", "odd_upper_U", "critical_B")],
                "Displayed generic anchor differs")


def main():
    input_rows = bind_inputs(HERE, AUTHOR_INPUTS)
    review_rows = bind_inputs(BASE, REVIEW_DEPENDENCIES)
    dependency_rows = bind_inputs(BASE, AUTHOR_DEPENDENCIES)
    spec = importlib.util.spec_from_file_location(
        "independent_fixed_dyadic_reviewer", BASE / "dyadic-extension/independent_dyadic_review.py")
    independent = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(independent)
    certificate = json.loads((HERE / "GENERAL_DYADIC_CERTIFICATE.json").read_text())
    require(certificate["dependency_sha256"] == AUTHOR_DEPENDENCIES, "Author dependency manifest differs")
    finite = certificate["finite_remainder"]
    supports = expected_supports()
    require(len(supports) == 19, "Independent prime-range support count failed")
    validate_inventory(finite, supports)
    print("Inputs and all 95 case inventories verified; independently rebuilding coefficients and minima.", flush=True)
    engine, vertices, computed = independent.verify_cases(finite["cases"])
    cores = verify_cores(engine, finite, supports)
    require(computed["class_minima"] == 2470 and computed["raw_vertices"] == 2565,
            "Independent finite computation count failed")
    nonpositive = [(ps, t, state, value) for (ps, t), rows in vertices.items()
                   for state, value in rows.items() if value <= 0]
    require(nonpositive == [((3, 5, 7), 1, (1, 1, 1), -Q(11, 420))],
            "Unexpected nonpositive raw vertex")
    prior = json.loads((BASE / "dyadic-extension/DYADIC_CERTIFICATE.json").read_text())
    inherited = finite["inherited_and_recomputed_critical_repair"]
    require(inherited == prior["special_105_two_valuation1"], "Critical repair changed")
    prior_receipt = json.loads((BASE / "dyadic-extension/INDEPENDENT_REVIEW.json").read_text())
    require(prior_receipt["critical_correlated_case"]["minimum"] == "13/60"
            and prior_receipt["critical_correlated_case"]["candidate_count"] == 72,
            "Direct correlated review receipt differs")
    repaired = {key: Q(3, 20) if key == ((3, 5, 7), 1) else min(rows.values())
                for key, rows in vertices.items()}
    for case in finite["cases"]:
        require(Q(case["resolved_lower_bound"]) == repaired[tuple(case["primes"]), case["two_valuation"]],
                "Resolved case bound differs")
    require(min(repaired.values()) == Q(finite["minimum_after_repair"]) == Q(7, 390) > DELTA,
            "Repaired finite lower bound failed")
    expected_checks = {"supports": 19, "valuation_cases": 95, "distinct_squarefree_cores": 69,
                       "class_minima_with_repetitions": 2470, "raw_vertices": 2565,
                       "raw_nonpositive_vertices": 1, "largest_core": 1239,
                       "largest_odd_k_window_endpoint": 3717}
    require(finite["checks"] == expected_checks and cores["odd_cores"] == 69 and cores["largest_core"] == 1239,
            "Published finite inventory differs")
    anchors = verify_anchors(certificate)
    base = verify_two_prime_base(certificate, vertices, finite)
    verify_displayed_tables((HERE / "GENERAL_DYADIC_POSITIVITY.md").read_text(), repaired, anchors)
    tail = (2-Q(1, 64))/105-Q(5, 4)/128
    require(tail == Q(certificate["universal_dyadic_tail_at_t6"]) == Q(491, 53760) > DELTA,
            "General dyadic tail differs")
    require(Q(certificate["uniform_lower_bound"]) == DELTA and Q(1, 210) > DELTA,
            "Uniform theorem constant failed")
    result = {
        "result": "PASS: independent exact arithmetic and consistency review of all-three-odd-primes positivity",
        "inputs": input_rows, "review_dependencies": review_rows, "author_dependencies": dependency_rows,
        "independent_reviewer_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "methods": [
            "No author code imported; reused the separately frozen independent arithmetic helper.",
            "Divisor-sum Ramanujan coefficients with exact Newton recurrences reconstruct every core.",
            "Exact cyclotomic factor and finite reciprocal-cofactor identities prove the complete periods.",
            "Kernel values sum actual powers-of-2 divisors instead of the author's signed kernel implementation.",
            "All divisibility-class minima, first witnesses, candidate counts, and vertex decompositions are compared.",
            "The unchanged correlated repair reuses its hash-bound full Newton review over all 24 divisors of 420.",
        ],
        "finite_inventory": expected_checks, "independent_core_construction": cores,
        "raw_case_minima": computed["raw_case_minima"],
        "critical_repair": {"raw_negative_vertex": "(3,5,7), t=1, BBB=-11/420",
                            "repaired_bound": "3/20", "direct_correlated_minimum": "13/60",
                            "reused_unchanged_frozen_review": True},
        "minimum_after_repair": "7/390", "generic_anchors": anchors,
        "two_prime_base_and_added_prime": base, "universal_tail_at_t6": str(tail),
        "uniform_lower_bound": str(DELTA),
        "manual_consistency_review": {
            "prime_range_partition": "PASS: every ordered triple is in an anchor range, the added-prime range, or one of the 19 finite supports.",
            "zero_exponents": "PASS: unused primes can complete a shorter support; all bounds and the convex envelope permit zero exponents.",
            "generic_monotonicity": "PASS: L increases and U decreases in each coordinate; at positive L the dyadic bound increases with t.",
            "added_prime_budget": "PASS: all four supports containing r have total absolute budget 3/(2(r-1)); the dyadic absolute weight is below 2.",
            "degree1_edge": "PASS: only an upper bound is used at the possible degree 1 in the negative term; s_N(1)=0.",
            "all_degree_and_all_exponent_reduction": "PASS by the unchanged independently reviewed fixed-family kernel and convex-segment arguments, which apply to every odd prime support.",
            "displayed_tables": "PASS: all 95 finite minima and the three anchor rows agree exactly with the independent computation.",
        },
        "parent_agent_analytical_review": {
            "reviewer": "/root",
            "result": "PASS: independent manual review of the frozen final note found no proof gap.",
            "checked": ["All-case prime partition and zero-exponent completion", "Exact L/U hypotheses and monotone B anchors",
                        "Degree-1 negative term", "The 3/20 two-prime dyadic base",
                        "The all-positive-degree added-r budget 3/[2(r-1)] and the r>=23 lower bound 3/220"],
            "provenance": "Parent-agent review explicitly communicated during this task; its content is recorded here, not represented as a separate proof-assistant certificate.",
        },
        "scope": {
            "external_height_bounds": "Dependencies of the already reviewed odd-family proof; no new primary-source claim introduced here.",
            "full_claim": "Every positive M with at most three distinct odd prime divisors, arbitrary prime exponents, every n>=2: s_M(n)>=1/153720.",
            "lean_checked": False, "catalogue_problem_closed": False,
            "four_or_more_odd_primes": "Not covered; the unrestricted sign problem remains open.",
        },
    }
    output = HERE / "INDEPENDENT_REVIEW.json"
    output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"result": result["result"], "inventory": expected_checks,
                      "uniform_lower_bound": str(DELTA), "receipt": binding(output, HERE)}, indent=2))


if __name__ == "__main__":
    main()
