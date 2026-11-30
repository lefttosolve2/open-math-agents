"""Compute the two signed quotients modulo 27 with exact integer arithmetic.

Pass the JSON produced by cubic_supersingular_precision_234446.py. It
contains the nine certified Mazur–Tate coefficient lists through level 8.
"""

import json
from pathlib import Path
import sys

from supersingular_234446 import check_queue, jet, reduced_pair


def quotient_remainder(jet_values, degree):
    """Degree j of the quotient by T^4*(T^2+3*T+3), for j <= degree."""
    f = jet_values[4:]
    return [
        (f[j + 2] - 3 * (f[j + 3] + f[j + 4])
         + 9 * (f[j + 4] + 2 * f[j + 5] + f[j + 6])) % 27
        for j in range(degree + 1)
    ]


def main():
    certificate = json.loads(Path(sys.argv[1]).read_text())
    theta = certificate['theta']
    assert [len(entry) for entry in theta] == [3**n for n in range(9)]
    check_queue(theta)
    jets = [jet(coordinate, 17, 27) for coordinate in reduced_pair(theta, 8)]
    assert all(row[:4] == [0] * 4 for row in jets)
    result = [quotient_remainder(row, 6) for row in jets]
    assert result == [[18, 9, 18, 21, 3, 21, 22], [24, 15, 17, 12, 9, 8, 5]]
    print('Signed quotients modulo (27, T^7):', result)


if __name__ == '__main__':
    main()
