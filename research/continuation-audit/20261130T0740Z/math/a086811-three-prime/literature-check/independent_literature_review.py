#!/usr/bin/env python3
"""Replay exact corollaries and five local pairing weights, not the 512 scan.

Standard library only; no author imports. Public-source interpretation and
the uniform proof are in the hash-bound independent review note. Root
recomputed all 760 reduced weights. The 6,144-divisor replay is the author's
check; this reviewer uses an independent closed Euler-product calculation.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, lcm, prod
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
EXPECTED = {
    'PRIMARY_SOURCE_REVIEW.md': '98608ba12f46e321ffe272c0bee60c27fa1b562f89dc4de068cb9c05fc4513b9',
    'check_existing_interval.py': '0303218a1da1e80063d6fcbd8a6ac23594c425cbcb692a7c106079a17a10bd56',
    'FINITE_SOURCE_MATCH.json': '59d940edb6b19b3337374be9d01433a2c52254cd9611521bd7a60e031ffd168b',
    'LITERATURE_INDEPENDENT_REVIEW.md': 'a123704817efb7149789c4a564e12563c17d363f801fec451c18f7a9c0861f7b',
    'SOURCE_REFERENCES.json': '379e82f198ea70e533d021757fc56b638c0d153083395caa624136cd97935bda',
    '../canonical-coefficients/CANONICAL_INTERVAL_512.json': 'ed1f5d31feec82195f16d89b150ee0f1433c911e189206a6c0896076958dbdfb',
    '../canonical-coefficients/CANONICAL_INTERVAL_512.md': '386674a8d4326e13a2ea5f00e9fc280bacd3c8c8c4356539c69447d17a21c9d7',
    '../canonical-coefficients/INDEPENDENT_REVIEW.json': 'b0fb8ee3a3dc637b3a7da447ad545f29e329e4ae4f42e5b07067a8359584f300',
    '../canonical-coefficients/independent_interval_review.py': '83f40b99310bd3f960132ef6016c797e23900f18a37b2b81f1c38541ee181f11',
    '../canonical-coefficients/ANALYTIC_REVIEW.json': 'caa5935317cb70d4570b8e3d292442ab8e3e14f4c9cb8f561279b9dc15136711',
    '../canonical-transfer/CANONICAL_TRANSFER.md': '1f7798e4b5185aadffa6a281dbd345c2d01567244ded70e80107c478adeba3ae',
    '../canonical-transfer/TRANSFER_REVIEW.json': 'ea9d7ba29f7119afc73ba74e3e18e274fef1011ccb083576d3be112cad4717ba',
    '../odd-prime-pairing/ODD_PRIME_PAIRING_OBSTRUCTION.md': '7377b3494734c2b86e4c6c4329c6d89532e155e828e665ddd0341cc5df583139',
    '../odd-prime-pairing/signed_partition_fiber.py': 'dd78f88c199e63fefdca469f1c2af50171c4262dafa5e956e95887e996cc694a',
    '../odd-prime-pairing/ODD_PRIME_PAIRING_CERTIFICATE.json': 'ba01700c0aa5e9dd4fd8042e0d69140f419fbbc1958cfdaa353cb6fc7945cd03',
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_json(relative):
    return json.loads((HERE / relative).read_text())


def prime_list(n):
    sieve = bytearray(b'\1') * (n + 1)
    sieve[:2] = b'\0\0'
    for d in range(2, isqrt(n) + 1):
        if sieve[d]:
            sieve[d*d:n+1:d] = bytes((n-d*d)//d + 1)
    return [j for j in range(2, n+1) if sieve[j]]


def factor(n):
    answer = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            answer[d] = answer.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        answer[n] = 1
    return answer


def mobius(n):
    factors = factor(n)
    return 0 if any(v > 1 for v in factors.values()) else (-1)**len(factors)


def local_coefficient(exponent, degree):
    """Generalized binomial recurrence, unlike the author's case function."""
    value = Q(1)
    for j in range(degree):
        value *= Q(j - exponent, j + 1)
    assert value.denominator == 1
    return int(value)


def paired_at_lcm(counts):
    modulus = lcm(*counts)
    result = 0
    for sign in (1, -1):
        result += prod(local_coefficient(sign*mobius(modulus//part), multiplicity)
                       for part, multiplicity in counts.items())
    return modulus, result


def main():
    bound = {}
    for relative, expected in EXPECTED.items():
        data = (HERE / relative).read_bytes()
        actual = digest(data)
        assert actual == expected, (relative, actual, expected)
        bound[relative] = {'sha256': actual, 'bytes': len(data)}

    old = read_json('../canonical-coefficients/CANONICAL_INTERVAL_512.json')
    prior = read_json('../canonical-coefficients/INDEPENDENT_REVIEW.json')
    assert prior['status'] == 'PASS'
    assert prior['all_511_exact_rows_match'] is True
    assert prior['author_certificate_sha256'] == EXPECTED['../canonical-coefficients/CANONICAL_INTERVAL_512.json']
    assert prior['reviewer_sha256'] == EXPECTED['../canonical-coefficients/independent_interval_review.py']

    rows = {row['n']: row for row in old['rows']}
    assert len(old['rows']) == len(rows) == 511
    assert sorted(rows) == list(range(2, 513))
    primes = prime_list(512)
    assert old['primes'] == primes
    extrema = {}
    expected_finite = {
        'status': 'EXACT_COROLLARIES_OF_FROZEN_REVIEWED_INPUT',
        'input_sha256': EXPECTED['../canonical-coefficients/CANONICAL_INTERVAL_512.json'],
        'interval': [2, 512], 'no_new_coefficient_computation': True,
        'quantities': {},
    }
    for key in ('e_n', 'squarefree_h_n'):
        values = {n: Q(row[key]) for n, row in rows.items()}
        minimum, maximum = min(values.values()), max(values.values())
        minima = sorted(n for n, value in values.items() if value == minimum)
        maxima = sorted(n for n, value in values.items() if value == maximum)
        assert minima == [211] and maxima == [2]
        assert all(Q(1, 81) < value <= Q(1, 2) for value in values.values())
        extrema[key] = {'minimum': str(minimum), 'minimum_indices': minima,
                        'maximum': str(maximum), 'maximum_indices': maxima}
        expected_finite['quantities'][key] = {
            'minimum': {'n': 211, 'value': str(minimum)},
            'maximum': {'n': 2, 'value': str(maximum)},
            'all_511_between_one_over_81_strict_and_one_half_inclusive': True,
        }

    assert all(Q(rows[q]['squarefree_h_n']) == Q(rows[q]['e_n']) for q in primes)
    double_primes = [q for q in primes if 2 < q and 2*q <= 512]
    assert len(double_primes) == 53
    for q in double_primes:
        assert Q(rows[2*q]['squarefree_h_n']) == (
            Q(rows[2*q]['e_n']) + Q(rows[q]['e_n'])/2 - Q(1, 2*q*(q+1)))
    expected_finite['published_2011_lemma21_part2'] = {
        'primes_checked': double_primes, 'all_exact_equalities_match': True}
    correction = Q(rows[30]['e_n']) - Q(rows[30]['squarefree_h_n'])
    assert correction == Q(rows[30]['prime_power_correction']) == Q(-4093, 40320)
    expected_finite['negative_power_correction_example'] = {
        key: rows[30][key] for key in ('n', 'e_n', 'squarefree_h_n', 'prime_power_correction')}
    assert read_json('FINITE_SOURCE_MATCH.json') == expected_finite
    seesaw = Q(rows[34]['e_n']) - Q(rows[35]['e_n'])
    assert seesaw == Q(-18059, 4626720)

    # The only negative-Mobius odd parts of residual degree at most seven.
    residual_parts = [j for j in range(3, 8, 2) if mobius(j) == -1]
    assert residual_parts == [3, 5, 7]
    residuals = []
    for multiplicities in product(*(range(7//part + 1) for part in residual_parts)):
        total = sum(part*m for part, m in zip(residual_parts, multiplicities))
        if total <= 7:
            counts = {part: m for part, m in zip(residual_parts, multiplicities) if m}
            if total < 7:
                counts[1] = 7-total
            residuals.append(counts)
    assert len(residuals) == 5
    certificate = read_json('../odd-prime-pairing/ODD_PRIME_PAIRING_CERTIFICATE.json')
    certified_rows = {tuple(sorted((int(k), v) for k, v in row['multiplicities'].items())): row
                      for row in certificate['fiber_rows']}
    assert len(certified_rows) == 5
    primes37 = prime_list(37)
    D37 = prod((Q(p+1, p) for p in primes37), start=Q(1))
    divisor_count = 3 * 2**(len(primes37)-1)
    assert divisor_count == 6144
    recomputed_fiber = []
    for residual in residuals:
        counts = dict(residual)
        counts[15] = 2
        assert sum(part*m for part, m in counts.items()) == 37
        L, paired = paired_at_lcm(counts)
        R = prod(p+1 for p in factor(L))
        reduced = Q(paired, 6*R)
        # Closed finite Euler product, not enumeration of the 6,144 divisors.
        complement = prod((Q(p+1, p) for p in primes37 if L % p), start=Q(1))
        ordinary = Q(paired, 2*L) * complement / D37
        assert ordinary == 3*reduced
        row = certified_rows[tuple(sorted(counts.items()))]
        assert row['L'] == L and row['paired_Euler_integer_T'] == paired
        assert row['prime_weight_denominator'] == R
        assert Q(row['reduced_prime_contribution']) == reduced
        assert Q(row['literal_full_canonical_partition_contribution']) == ordinary
        assert row['literal_divisors_enumerated'] == divisor_count
        nonzero_divisors = 2**(len(primes37)-len(factor(L))) if paired else 0
        assert row['literal_nonzero_divisor_count'] == nonzero_divisors
        recomputed_fiber.append({
            'multiplicities': dict(sorted(counts.items())), 'lcm': L,
            'paired_term': paired, 'reduced_weight': str(reduced),
            'ordinary_weight': str(ordinary),
            'nonzero_divisor_count_from_closed_product': nonzero_divisors,
        })
    recomputed_fiber.sort(key=lambda row: tuple((k, v) for k, v in row['multiplicities'].items()))
    positive = sum((Q(r['reduced_weight']) for r in recomputed_fiber if Q(r['reduced_weight']) > 0), Q())
    negative = -sum((Q(r['reduced_weight']) for r in recomputed_fiber if Q(r['reduced_weight']) < 0), Q())
    assert positive == Q(1,144) and negative == Q(17,1152)
    assert positive-negative == Q(-1,128)
    assert Q(certificate['fiber_total']) == positive-negative
    assert Q(certificate['literal_ordinary_partition_fiber_total']) == 3*(positive-negative)
    assert certificate['literal_divisor_verification'] == {
        'modulus': 37*prod(primes37), 'divisor_count': divisor_count,
        'normalizer_D37': str(D37), 'all_five_weights_match': True}
    e37 = Q(rows[37]['e_n'])
    assert e37 == Q(19073,544320) > 0
    outside = e37-(positive-negative)
    assert outside == Q(46651,1088640)
    assert Q(certificate['complete_odd_partition_formula']['e37']) == e37
    assert Q(certificate['complete_odd_partition_formula']['remaining_reduced_sum_after_fiber']) == outside

    result = {
        'schema': 'a086811-independent-literature-and-prime-fiber-review-v1',
        'status': 'PASS',
        'bound_inputs': bound,
        'reviewer_sha256': digest(Path(__file__).read_bytes()),
        'author_modules_imported': False,
        'new_coefficient_scan_performed': False,
        'public_source_review': {
            'method': 'Direct primary-source reading plus selected preprint and survey page images; exact references in SOURCE_REFERENCES.json.',
            'mean_to_canonical_factor': 'e_n = (pi^2/6) M(a_r(n))',
            'theorem5_to_canonical_factor': 'e_q = (1/3) times the source signed odd-part sum',
            'paired_to_reduced_weight': 'T_lambda(L) / (6 product_{p|L}(p+1))',
            'ordinary_to_reduced_factor': 3,
            'squarefree_notation': 'h_n = g_n = zeta(2) M(mu(r)^2 a_r(n))',
            'oeis_normalization': 'n product_{p<=n}(p+1) e_n',
            'indexed_oeis_only': True,
            'survey_literal_degree_one_exception_confirmed': True,
            'integrality_distinguished_from_sign': True,
            'see_saw_disproof_distinguished_from_sign': True,
            'no_exhaustive_absence_of_later_proof_claim': True,
        },
        'finite_corollaries': {
            'source_interval': [2,512], 'complete_row_count': 511,
            'all_author_finite_fields_match': True,
            'strict_lower_bound': '1/81', 'inclusive_upper_bound': '1/2',
            'extrema': extrema, 'prime_squarefree_equalities_count': len(primes),
            'odd_prime_doubling_equalities_count': len(double_primes),
            'odd_primes_doubled': double_primes,
            'e30_minus_h30': str(correction), 'e34_minus_e35': str(seesaw),
        },
        'uniform_fiber_review': {
            'analytic_quantifiers': 'Every integer t>=1 for which q=30t+7 is prime.',
            'image': '15^(2t),1^7',
            'five_preimages_exhausted_by_residual_degree_seven': True,
            'uniformity_reason': 'The repeated 15 has multiplicity at least two; local coefficients for exponents +/-1 depend only on repeated versus singleton, not on t.',
            'analytic_proof_review': 'PASS; see the hash-bound review note.',
            'local_arithmetic_method': 'Generalized binomial recurrence and closed finite Euler product; no author code and no full partition replay.',
            'witness_degree': 37,
            'five_recomputed_rows': recomputed_fiber,
            'positive_capacity': str(positive), 'negative_demand': str(negative),
            'reduced_deficit': str(negative-positive),
            'ordinary_fiber_total': str(3*(positive-negative)),
            'e37_from_previously_reviewed_input': str(e37),
            'outside_reduced_sum': str(outside),
            'complete_760_partition_replay_here': False,
            'literal_6144_divisor_replay_here': False,
        },
        'remaining_prime_route': {
            'target': 'Construct a uniform degree-preserving cross-fiber weighted allocation or another structured aggregation.',
            'negative_row_requirement': 'sum_nu rho(lambda,nu) >= -w_q(lambda)',
            'positive_column_capacity': 'sum_lambda rho(lambda,nu) <= w_q(nu)',
            'net_capacity_required_outside_each_obstructed_fiber': '1/128',
            'unweighted_pair_counts_sufficient': False,
            'uniform_cross_fiber_allocation_proved': False,
            'all_prime_sign_theorem_proved': False,
            'composite_degrees_resolved': False,
        },
        'limitations': [
            'The prior exact 512 computation is reused by hash, not re-executed.',
            'Root independently recomputed all 760 reduced weights; the 6,144-divisor enumeration is the author check. This reviewer independently verifies literal weights by a closed Euler product.',
            'The uniform family is an analytic proof; checking one local sign table is not presented as numerical proof of infinitely many cases.',
            'The fiber obstruction refutes only the stated fiberwise pairing; canonical e37 remains positive.',
            'No all-index positivity, catalogue acceptance, or exhaustive literature-status claim.',
        ],
    }
    out = HERE/'LITERATURE_INDEPENDENT_REVIEW.json'
    out.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    print(json.dumps({'status': result['status'], 'interval_rows':511,
                      'doubling_identities': len(double_primes),
                      'fiber_deficit': str(negative-positive),
                      'receipt': out.name, 'receipt_sha256':digest(out.read_bytes())}, sort_keys=True))


if __name__ == '__main__':
    main()
