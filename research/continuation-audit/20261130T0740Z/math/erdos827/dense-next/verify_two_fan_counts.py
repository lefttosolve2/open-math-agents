"""Exact finite arithmetic checks supporting TWO_RADIUS_SIX_CYCLE_EXCLUSION.md."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json


def partitions(total, cap):
    if total == 0:
        yield ()
    for first in range(min(total, cap), 0, -1):
        for rest in partitions(total - first, first):
            yield (first, *rest)


def main():
    records = {}
    for cap, expected in [(5, 32), (6, 36)]:
        values = [(p, sum(k * (k - 1) for k in p)) for p in partitions(9, cap)]
        maximum = max(v for _, v in values)
        assert maximum == expected
        records[str(cap)] = {"all_partitions": [{"parts": list(p), "energy": v} for p, v in values],
                             "maximum": maximum,
                             "maximizers": [list(p) for p, v in values if v == maximum]}
    red = {(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)}
    blue = {(i, j) for i in range(3) for j in range(3)} - red
    assert len(red) == 5 and len(blue) == 4
    for graph in (red, blue):
        assert all(sum(x == i for x, y in graph) <= 2 for i in range(3))
        assert all(sum(y == j for x, y in graph) <= 2 for j in range(3))

    lam = Q(44, 3)
    coeff = {"F": -lam / 2, "x": 19 - 3 * lam / 2,
             "delta": 6 - 19 * lam / 2, "y": 60 - 113 * lam}
    assert coeff == {"F": Q(-22, 3), "x": Q(-3), "delta": Q(-400, 3), "y": Q(-4792, 3)}
    right = 22 * (864 * 58 - 46620) - (3 * 23310 - 3 * 3996)
    assert right == 18882
    f_cap = right // 22
    delta_cap = 2 * (right // 800)
    y_cap = right // 4792
    partial_cap = f_cap // 53
    saturated_floor = 58 - partial_cap
    w_cap = comb(y_cap, 2)
    assert (f_cap, delta_cap, y_cap, partial_cap, saturated_floor, w_cap) == (858, 46, 3, 16, 42, 3)
    assert 32 * w_cap == 96 and 36 * w_cap == 108

    result = {"scope": "Exact arithmetic verification only; the fan geometry and marked-count injection are proved in the companion note. No geometric realizability of the sharp numerical coloring is claimed.",
              "partition_bounds": records,
              "graph_only_5_plus_4_coloring": {"red": [list(e) for e in sorted(red)], "blue": [list(e) for e in sorted(blue)]},
              "retained_coefficients": {k: str(v) for k, v in coeff.items()},
              "K58_boundary": {"budget_rhs": right, "F_at_most": f_cap, "even_delta_at_most": delta_cap,
                               "y_at_most": y_cap, "partial_dense_fans_at_most": partial_cap,
                               "saturated_dense_fans_at_least": saturated_floor,
                               "W_at_most": w_cap, "P_at_most": 32 * w_cap, "unrefined_P_cap": 36 * w_cap},
              "open_bridge": "The marked energy P may count the same unmarked ordered triangle pair more than once. No subtraction from global E1 is licensed without a separate multiplicity argument."}
    output = Path(__file__).with_name("TWO_FAN_COUNT_CERTIFICATE.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"output": str(output), "boundary": result["K58_boundary"]}, indent=2))


if __name__ == "__main__":
    main()
