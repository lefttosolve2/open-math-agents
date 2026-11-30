#!/usr/bin/env python3
"""One compact exact boundary probe, using the frozen author's evaluator.

This is author exploration, not an independent review. No full new table
or catalogue acceptance is asserted. All primes through 1024 are retained.
"""
from fractions import Fraction
from pathlib import Path
from math import isqrt
import hashlib
import importlib.util
import json
import time

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent/'canonical-coefficients/canonical_interval.py'
SOURCE_SHA = 'af6fd4c2b02d8bc33b9ceca183d674038d51c646d7ef303124e9e0c38912cb57'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest() == SOURCE_SHA
spec = importlib.util.spec_from_file_location('frozen_author_interval', SOURCE)
author = importlib.util.module_from_spec(spec)
spec.loader.exec_module(author)

started = time.monotonic()
e, h, meta = author.compute(1024, isqrt(1024), progress=True)
old_path = SOURCE.parent/'CANONICAL_INTERVAL_512.json'
old = json.loads(old_path.read_text())
assert all(e[row['n']] == Fraction(row['e_n']) for row in old['rows'])
result = {
    'status': 'AUTHOR_EXPLORATION_NOT_INDEPENDENTLY_REVIEWED',
    'scope': 'One exact dyadic boundary B_(2,512)=e1024-e512/2; all primes through1024, single cutoff32.',
    'source_evaluator_sha256': SOURCE_SHA,
    'old_certificate_sha256': hashlib.sha256(old_path.read_bytes()).hexdigest(),
    'degree': 1024,
    'cutoff': meta['cutoff'],
    'small_primes': meta['small_primes'],
    'large_primes': meta['large_primes'],
    'core_count': meta['core_count'],
    'core_metadata_sha256': author.array_hash(meta['core_hashes']),
    'joint_metadata_sha256': author.array_hash(meta['joint_numerator_sha256']),
    'all_scale_accounting_sha256': author.array_hash(meta['scale_accounting']),
    'full_coefficient_array_sha256': meta['full_coefficients_sha256'],
    'squarefree_coefficient_array_sha256': meta['squarefree_coefficients_sha256'],
    'all_511_previously_certified_values_match': True,
    'e_512': str(e[512]),
    'e_1024': str(e[1024]),
    'squarefree_h_1024': str(h[1024]),
    'prime_power_correction_1024': str(e[1024]-h[1024]),
    'B_2_512': str(e[1024]-e[512]/2),
    'B_2_512_strictly_positive': e[1024]-e[512]/2 > 0,
    'exact_rational_bounds': {
        'e1024_greater_than_2_over_25': e[1024] > Fraction(2,25),
        'e1024_less_than_1_over_12': e[1024] < Fraction(1,12),
        'B2_512_greater_than_1_over_54': e[1024]-e[512]/2 > Fraction(1,54),
    },
}
out = HERE/'DYADIC_1024_AUTHOR_PROBE.json'
out.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
print(json.dumps({'output': str(out), 'e_1024': result['e_1024'],
                  'B_2_512': result['B_2_512'],
                  'positive': result['B_2_512_strictly_positive'],
                  'elapsed_seconds_diagnostic_only': round(time.monotonic()-started,3)}, indent=2), flush=True)
