"""Exact finite-block extinction certificate for oriented bond percolation.

Michael Jorgensen (@jorgy72), with ChatGPT / Codex (OpenAI).
This reproduces a weak rigorous lower bound; it is not a record improvement.
The README proves the finite-block criterion. Only Python integer arithmetic
and fractions are used. No simulation or floating-point calculation occurs.
"""
import json
from fractions import Fraction


def reachable_distribution(n, p):
    """Return (integer state weights, denominator) on diagonal n.

    Bit j means vertex (j, t-j) is reachable at time t. Each state weight
    sums the Bernoulli configuration weights of all t(t+1) cone edges,
    with common denominator p.denominator ** (t * (t + 1)).
    """
    if not isinstance(n, int) or n < 0 or not 0 <= p <= 1:
        raise ValueError("invalid block length or probability")
    a, b = p.numerator, p.denominator
    weights, denominator = {1: 1}, 1
    for t in range(n):
        next_weights = {}
        for mask, state_weight in weights.items():
            transitions = {0: 1}
            active = bin(mask).count("1")
            for j in range(t + 2):
                incoming = (mask >> j) & 1
                if j:
                    incoming += (mask >> (j - 1)) & 1
                if not incoming:
                    continue
                fail = (b - a) ** incoming
                success = b ** incoming - fail
                expanded = {}
                for child, weight in transitions.items():
                    if fail:
                        expanded[child] = weight * fail
                    if success:
                        expanded[child | (1 << j)] = weight * success
                transitions = expanded
            # Edges out of unreachable parents cannot affect reachability.
            # Summing over each such unused edge multiplies the weight by b.
            unused_factor = b ** (2 * (t + 1 - active))
            for child, transition_weight in transitions.items():
                next_weights[child] = next_weights.get(child, 0) + (
                    state_weight * unused_factor * transition_weight
                )
        denominator *= b ** (2 * (t + 1))
        weights = next_weights
        if sum(weights.values()) != denominator:
            raise ArithmeticError("probability mass is not exactly one")
        if any(mask >= 1 << (t + 2) or w < 0 for mask, w in weights.items()):
            raise ArithmeticError("invalid reachable state or negative weight")
    return weights, denominator


def expected_size(n, p):
    weights, denominator = reachable_distribution(n, p)
    numerator = sum(bin(mask).count("1") * weight for mask, weight in weights.items())
    return Fraction(numerator, denominator)


def enclosure():
    p0 = Fraction(11, 20)
    n = 8
    moment = expected_size(n, p0)
    if not moment < 1:
        raise ArithmeticError("the finite-block extinction criterion failed")
    print(json.dumps({"block_length": n, "p0": str(p0),
                      "expected_reachable_vertices": str(moment),
                      "criterion": "expected_reachable_vertices < 1"}))
    # README: exact first-moment block contraction proves theta(p)=0
    # for every p <= p0. At p=1 every directed edge is open.
    return p0, Fraction(1)


if __name__ == "__main__":
    lo, hi = enclosure()
    print(json.dumps({"interval": [str(lo), str(hi)]}))
