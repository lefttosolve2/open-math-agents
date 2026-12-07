"""Finite-block certificate for the symmetric one-way BB84 threshold."""

import json
import math
import os
from fractions import Fraction

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np
from mpmath import iv

LOWER = "1337/10000"
UPPER = "0.14644660940672624"
INNER = 16_384
OUTER = 2**21
CUTOFF = 255
SECTOR_RADIUS = 400
GRID_RADIUS = 43
MIX = 1000
UNIT_ROUNDOFF = 2.0**-53
# Bounds the *accumulated* absolute contribution of subnormal rounding in
# any of the array reductions below, including conservative allowance for FTZ.
TINY = 2.0**-960
iv.dps = 45


def down(x):
    return np.nextafter(x, 0.0)


def up(x):
    return np.nextafter(x, np.inf)


def endpoints(values):
    """Convert nonnegative scalar intervals to enclosing binary64 arrays."""
    return (
        down(np.array([float(value.a) for value in values])),
        up(np.array([float(value.b) for value in values])),
    )


def sum_squares(array):
    """Enclose the squared Euclidean norm by an explicit pairwise sum."""
    level = np.square(array).ravel()
    depth = level.size.bit_length()
    while level.size > 1:
        pairs = level.size // 2
        combined = level[: 2 * pairs : 2] + level[1 : 2 * pairs : 2]
        if level.size % 2:
            combined = np.concatenate((combined, level[-1:]))
        level = combined
    estimate = iv.mpf(float(level[0]))
    rounding = (8 * UNIT_ROUNDOFF * (depth + 2)) * estimate + TINY
    return iv.mpf([max(0, (estimate - rounding).a), (estimate + rounding).b])


def product_error(length, product_norm):
    """Frobenius error for a binary64 product with the given dot length."""
    return (8 * UNIT_ROUNDOFF * length) * product_norm + TINY


def prior():
    shifts = [iv.mpf(6 * k) / 5 for k in range(-GRID_RADIUS, GRID_RADIUS + 1)]
    raw = [iv.exp(-((shift - 8) ** 2) / 60) for shift in shifts]
    normalizer = MIX * sum(raw)
    weights = [((MIX - 1) * w + wr) / normalizer for w, wr in zip(raw, reversed(raw))]
    biases = [shift / math.isqrt(INNER) for shift in shifts]
    return biases, weights


def bob_affinity(p, biases, weights):
    """Enclose the binomial-mixture affinity using interval recurrences."""
    odds = [iv.mpf(INNER - j) / (j + 1) for j in range(INNER)]
    probabilities = [iv.mpf(0) for _ in range(INNER + 1)]
    for bias, weight in zip(biases, weights):
        success = (1 + (1 - 2 * p) * bias) / 2
        ratio = success / (1 - success)
        term = weight * (1 - success) ** INNER
        for j, multiplier in enumerate(odds):
            probabilities[j] += term
            term *= ratio * multiplier
        probabilities[INNER] += term
    return sum(iv.sqrt(left * right) for left, right in zip(probabilities, reversed(probabilities)))


def factors(degree, square_weights, diagonal, subdiagonal):
    """Enclose absolute entries of the weighted symmetric-power factors."""
    indices = np.arange(CUTOFF)
    offset = indices[:, None] - indices[None, :]
    strict = offset[:, None, :] > 0
    denominator = np.maximum(1, offset)
    geometry = np.sqrt(indices * (degree + 1 - indices))[:, None]
    step_lo = down(down(geometry) / denominator)[:, None, :]
    step_hi = up(up(geometry) / denominator)[:, None, :]
    step_lo = np.where(strict, down(step_lo * subdiagonal[0][None, :, None]), 1.0)
    step_hi = np.where(strict, up(step_hi * subdiagonal[1][None, :, None]), 1.0)
    scale_lo, scale_hi = endpoints([iv.sqrt(w) for w in square_weights])
    shape = (CUTOFF, scale_lo.size, CUTOFF)
    lo = np.empty(shape, dtype=np.float64)
    hi = np.empty(shape, dtype=np.float64)
    lo[0, :, 0], hi[0, :, 0] = scale_lo, scale_hi
    for j in range(1, CUTOFF):
        lo[0, :, j] = down(lo[0, :, j - 1] * diagonal[0])
        hi[0, :, j] = up(hi[0, :, j - 1] * diagonal[1])
    for i in range(1, CUTOFF):
        lo[i] = down(lo[i - 1] * step_lo[i])
        hi[i] = up(hi[i - 1] * step_hi[i])
    low_triangle = offset[:, None, :] >= 0
    return np.where(low_triangle, lo, 0.0), np.where(low_triangle, hi, 0.0)


def sector_affinity(lo, hi, signs, same_parity):
    """Lower-bound a compressed sector's affinity via a square-root residual."""
    mass = sum_squares(lo)
    factor_error = iv.sqrt(sum_squares(up(hi - lo))).b
    factor_norm = iv.sqrt(mass).b
    state_norm = factor_norm + factor_error
    gram_error = factor_error * (factor_norm + state_norm)

    triangular = np.ascontiguousarray((lo * signs).transpose(1, 0, 2))
    components = triangular @ triangular.transpose(0, 2, 1)
    matrix = np.sum(components, axis=0)
    gram_error += product_error(2 * (CUTOFF + triangular.shape[0]), mass.b)

    # Eigenpairs only propose an R. The proof uses H = R R^T, so it holds
    # regardless of how accurate or orthogonal those eigenpairs are.
    values, vectors = np.linalg.eigh(matrix)
    r = vectors * np.sqrt(np.sqrt(np.maximum(values, 0.0)))
    h = r @ r.T
    h_error = product_error(CUTOFF, sum_squares(r).b)
    h_norm = iv.sqrt(sum_squares(h)).b
    h_squared = h @ h
    residual = iv.sqrt(sum_squares(up(np.abs(h_squared - matrix)))).b
    residual += gram_error
    residual += product_error(CUTOFF, h_norm**2)
    residual += h_error * (2 * h_norm + h_error)
    # Powers–Størmer: ||sqrt(A) - H||_F² <= ||A - H²||_1.
    root_error = iv.sqrt(iv.sqrt(CUTOFF) * residual) + h_error
    affinity = sum_squares(h[same_parity]) - sum_squares(h[~same_parity])
    affinity -= root_error * (state_norm + h_norm)
    return max(0, affinity.a), mass.a


def eve_affinity(p, biases, weights):
    u = 1 - p
    diagonal = endpoints([iv.sqrt(p * (1 - t**2) / u) for t in biases])
    subdiagonal = endpoints([abs(t) * iv.sqrt(p / u) for t in biases])
    offset = np.arange(CUTOFF)[:, None] - np.arange(CUTOFF)[None, :]
    same_parity = offset % 2 == 0
    negative_bias = np.array([float(t.a) < 0 for t in biases])
    signs = np.where(negative_bias[None, :, None] & ~same_parity[:, None, :], -1, 1)
    q = Fraction(LOWER)
    center = INNER * q.numerator // q.denominator
    first = center - SECTOR_RADIUS
    last = center + SECTOR_RADIUS
    k_weight = iv.mpf(math.comb(INNER, first)) * u ** (INNER - first) * p**first
    bias_weights = [w * (1 - t**2) ** first for w, t in zip(weights, biases)]
    bias_updates = [1 - t**2 for t in biases]
    affinity_lower = iv.mpf(0)
    mass_lower = iv.mpf(0)
    for k in range(first, last + 1):
        degree = INNER - 2 * k
        schur_weight = k_weight * iv.mpf(degree + 1) / (INNER - k + 1)
        lo, hi = factors(degree, [schur_weight * w for w in bias_weights], diagonal, subdiagonal)
        affinity, mass = sector_affinity(lo, hi, signs, same_parity)
        affinity_lower += affinity
        mass_lower += mass
        k_weight *= p / u * iv.mpf(INNER - k) / (k + 1)
        bias_weights = [w * update for w, update in zip(bias_weights, bias_updates)]

    omitted = (1 - mass_lower).b
    # The reflected priors have likelihood ratio at most MIX - 1. This
    # gives linear, rather than square-root, dependence on discarded mass.
    full_lower = affinity_lower - 2 * (1 + iv.sqrt(MIX - 1)) * omitted
    return full_lower.a, omitted


def main():
    np.seterr(over="raise", invalid="raise", divide="raise")
    normal_minimum = np.finfo(np.float64).tiny
    if normal_minimum * np.float64(0.5) != 2.0**-1023 or up(np.float64(0)) != 2.0**-1074:
        raise RuntimeError("The interval recurrences require gradual binary64 underflow")
    q = Fraction(LOWER)
    p = iv.mpf(q.numerator) / q.denominator
    upper = Fraction(UPPER)
    if not q < upper <= Fraction(1, 2) or 2 * (1 - 2 * upper) ** 2 > 1:
        raise RuntimeError("The rational upper endpoint fails the channel comparison")
    biases, weights = prior()
    bob_upper = bob_affinity(p, biases, weights).b
    print(f"Bob affinity upper bound < {math.nextafter(float(bob_upper), math.inf):.17g}", flush=True)
    eve_lower, omitted = eve_affinity(p, biases, weights)
    if not (iv.mpf(1) / 3 < eve_lower and 0 < bob_upper < eve_lower < 1):
        raise RuntimeError(f"Insufficient affinity bounds: Bob {bob_upper}, Eve {eve_lower}")
    penalty = 512 * iv.sqrt(OUTER) * (1 + iv.ln(2) - OUTER * iv.ln(bob_upper))
    log_margin = OUTER * (iv.ln(eve_lower) - iv.ln(bob_upper)) - iv.ln(penalty)
    if not log_margin.a > 0:
        raise RuntimeError(f"Outer repetition fails the positivity test: {log_margin}")
    print(f"Eve affinity lower bound > {math.nextafter(float(eve_lower), 0):.17g}")
    print(f"Omitted trace upper bound < {math.nextafter(float(omitted), math.inf):.17g}")
    print(f"Logarithmic positivity margin > {math.nextafter(float(log_margin.a), 0):.17g}")
    print(json.dumps({"interval": [LOWER, UPPER]}))


if __name__ == "__main__":
    main()
