import json
from fractions import Fraction


# Newhouse et al., equations (11) and (12). Destinations are one-based.
RETURN_TIMES = (2, 2, 2, 2, 5, 5, 6, 5, 2, 2, 6, 7, 6)
RETURN_DESTINATIONS = (
    (1, 2, 3, 4, 5, 6, 11, 12),
    (8, 13),
    (9,),
    (10,),
    (1, 2, 3, 3),
    (1, 2),
    (1, 1),
    (1, 1, 2, 2, 3, 3),
    (9, 10),
    (1, 2, 3, 4, 5, 6, 7, 8),
    (1, 1, 2, 2, 3, 3, 4, 4, 5, 5),
    (1, 1, 2, 2, 3, 3),
    (1, 1, 2, 2, 3, 3, 4, 4, 5, 5),
)


def tower_rows():
    starts = []
    size = 0
    for return_time in RETURN_TIMES:
        starts.append(size)
        size += return_time

    rows = []
    for start, return_time, destinations in zip(
        starts, RETURN_TIMES, RETURN_DESTINATIONS, strict=True
    ):
        rows.extend((start + level,) for level in range(1, return_time))
        rows.append(tuple(starts[destination - 1] for destination in destinations))
    assert len(rows) == size == 52
    return rows


def log_bounds(x, terms=24):
    assert x > 1
    y = (x - 1) / (x + 1)
    partial = 2 * sum(y ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    tail = 2 * y ** (2 * terms + 1) / ((2 * terms + 1) * (1 - y * y))
    return partial, partial + tail


def main():
    rows = tower_rows()
    weights = [1] * len(rows)
    for _ in range(1024):
        weights = [sum(weights[j] for j in row) for row in rows]

    largest = max(weights)
    weights = [weight * 10**24 // largest for weight in weights]
    assert min(weights) > 0

    # Bound the spectral radius by rational component ratios, rounded outward.
    scale = 10**18
    products = [sum(weights[j] for j in row) for row in rows]
    scaled_lower = min(scale * val // weight for val, weight in zip(products, weights))
    scaled_upper = max(
        (scale * val + weight - 1) // weight for val, weight in zip(products, weights)
    )
    assert all(
        scaled_lower * weight <= scale * val <= scaled_upper * weight
        for val, weight in zip(products, weights)
    )

    lower, upper = "0.46469925638150", "0.6932"
    tower_lower, _ = log_bounds(Fraction(scaled_lower, scale))
    _, tower_upper = log_bounds(Fraction(scaled_upper, scale))
    _, degree_upper = log_bounds(Fraction(2))
    assert Fraction("0.46469") < Fraction(lower) < tower_lower
    assert tower_upper < Fraction("0.46469925638151")
    assert degree_upper < Fraction(upper)
    print(json.dumps({"interval": [lower, upper]}))


if __name__ == "__main__":
    main()
