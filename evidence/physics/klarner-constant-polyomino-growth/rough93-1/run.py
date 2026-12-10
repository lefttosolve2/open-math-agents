"""Exact quantitative improvement of the width-27 cylinder lower bound."""
from fractions import Fraction
import json


WIDTH = 27
PUBLISHED = Fraction("4.00253176")
UNIT = Fraction(1, 10**27)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def verify_hook():
    hook = {(x, 0) for x in range(WIDTH + 1)} | {(0, 1)}
    size = WIDTH + 2
    require({(x + (WIDTH + 1)*y) % size for x, y in hook}
            == set(range(size)), "the hook must represent all tile classes")
    require((0, 0) in hook and all((x, 0) in hook for x in range(WIDTH + 1))
            and (0, 1) in hook, "the hook must be connected")
    pairs = [(x, y) for x, y in hook if (x + WIDTH, y - 1) in hook]
    require(pairs == [(0, 1)], "the hook must have one marker pair")
    return size


def passes(endpoint, size):
    z = 1/endpoint
    # Weighted total of nonempty subsets missing at least one marker endpoint.
    partition_factor = (1+z)**(size-2)*(1+2*z)-1
    beta = z**size/partition_factor
    return (PUBLISHED*z)**size*(1+beta) > 1


def lower_bound():
    size = verify_hook()
    lo, hi = 0, 10**7
    require(passes(PUBLISHED, size) and not passes(PUBLISHED+hi*UNIT, size),
            "the improvement search must be bracketed")
    while hi-lo > 1:
        mid = (lo+hi)//2
        if passes(PUBLISHED+mid*UNIT, size):
            lo = mid
        else:
            hi = mid
    answer = PUBLISHED+lo*UNIT
    require(answer>PUBLISHED and passes(answer, size), "lower endpoint verification")
    return answer


if __name__ == "__main__":
    result = lower_bound()
    print(json.dumps({"interval": [str(result), "4.5252"]}))
