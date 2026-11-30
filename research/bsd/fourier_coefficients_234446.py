# SPDX-License-Identifier: Apache-2.0
"""Compute the Hasse–Weil coefficients of 234446.a1 using integer arithmetic.

Run `python3 fourier_coefficients_234446.py 41000 coefficients.json` to
generate the input expected by the second-derivative interval calculation in
lefttosolve2/open-math-agents#140030. Entry n-1 of the output is a_n.

Good-prime traces come from the number of affine solutions of
y² + xy = x³ - x² - 79x + 289. At 2 and 117223 the reduction is
respectively nonsplit and split multiplicative. The local factor at each
prime gives the recurrence used to extend these traces to all integers.
"""

import argparse
import json
from pathlib import Path


BAD_TRACES = {2: -1, 117223: 1}


def good_prime_trace(prime: int) -> int:
    # Number of square roots of each residue modulo an odd prime.
    roots = bytearray(prime)
    roots[0] = 1
    for x in range(1, (prime + 1) // 2):
        roots[x * x % prime] = 2

    affine_count = sum(
        roots[(x * (x * (4 * x - 3) - 316) + 1156) % prime]
        for x in range(prime)
    )
    return prime - affine_count


def fourier_coefficients(limit: int) -> list[int]:
    """Return a_1 through a_limit, for a positive limit."""
    least_prime = [0] * (limit + 1)
    for prime in range(2, limit + 1):
        if least_prime[prime] == 0:
            for multiple in range(prime, limit + 1, prime):
                if least_prime[multiple] == 0:
                    least_prime[multiple] = prime

    coefficients = [0] * (limit + 1)
    coefficients[1] = 1
    for n in range(2, limit + 1):
        prime = least_prime[n]
        if n == prime:
            coefficients[n] = (
                BAD_TRACES[prime] if prime in BAD_TRACES else good_prime_trace(prime)
            )
            continue

        quotient = n // prime
        coefficients[n] = coefficients[prime] * coefficients[quotient]
        if prime not in BAD_TRACES and quotient % prime == 0:
            coefficients[n] -= prime * coefficients[quotient // prime]
    return coefficients[1:]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, help="highest coefficient index")
    parser.add_argument("output", type=Path, help="destination for the JSON coefficient list")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("limit must be positive")
    args.output.write_text(json.dumps(fourier_coefficients(args.limit)) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
