"""A right-edge drift certificate for square-lattice oriented bond percolation."""
import json

import numpy as np


WIDTH = 24
NUMERATOR = 1279
DENOMINATOR = 2000
GRID = 1 << 20


def transition(potential, exact=False):
    """Expected centered edge displacement plus next potential, for every profile."""
    width = potential.size.bit_length() - 1
    den = DENOMINATOR**2
    one = NUMERATOR * DENOMINATOR
    two = den - (DENOMINATOR - NUMERATOR)**2
    unit = GRID if exact else 1.0

    def mix(low, high, numerator):
        if exact:
            return low + ((high - low) * numerator + den - 1) // den
        return low + (high - low) * (numerator / den)

    # Table of continuations given y_0 = 0, indexed by y_1,...,y_(width+1).
    # For first success at k, the remaining known bits form the low end of
    # the new profile. Integrate the missing high bits under the iid tail law.
    fail = np.empty(2 * potential.size, dtype=potential.dtype)
    marginal = potential
    for k in range(1, width + 2):
        if k > 1:
            low, high = np.split(marginal, 2)
            marginal = mix(low, high, two)
        first_success = 1 << (k - 1)
        fail[first_success::2 * first_success] = marginal - k * unit
    tail_cost = ((den - two) * unit // two if exact
                 else (den - two) / two)
    fail[0] = marginal[0] - (width + 2) * unit - tail_cost

    # If y_0 succeeds, the next state is just y_1,...,y_width.
    table = fail.reshape(2, -1)
    for row in table:
        row[:] = mix(row, potential, one)
    table = table.ravel()

    # Eliminate y_j and insert old occupancy x_j at the same time.
    # Remaining high bits are future y's, low bits are already assigned x's.
    for j in range(1, width + 1):
        previous = table.reshape(-1, 2, 1 << (j - 1))
        output = np.empty_like(previous)
        low, high = previous[:, 0], previous[:, 1]
        if j == 1:  # x_0 = 1
            output[:, 0] = mix(low, high, one)
            output[:, 1] = mix(low, high, two)
        else:
            half = 1 << (j - 2)
            output[:, 0, :half] = low[:, :half]
            output[:, 0, half:] = mix(low[:, half:], high[:, half:], one)
            output[:, 1, :half] = mix(low[:, :half], high[:, :half], one)
            output[:, 1, half:] = mix(low[:, half:], high[:, half:], two)
        table = output.ravel()

    # The old bit x_(width+1) is forced occupied by the comparison process.
    low, high = table.reshape(2, -1)
    split = potential.size // 2
    result = np.empty_like(potential)
    result[:split] = mix(low[:split], high[:split], one)
    result[split:] = mix(low[split:], high[split:], two)
    return result + (GRID // 2 if exact else 0.5)


def find_witness():
    potential = np.zeros(1, dtype=np.float32)
    for width in (13, 17, 21, WIDTH):
        potential = np.tile(potential, (1 << width) // potential.size)
        for iteration in range(180):
            updated = transition(potential)
            change = updated - potential
            if width == WIDTH and change.max() < -0.00010:
                return potential
            if width < WIDTH and np.ptp(change) < 0.00010:
                break
            potential = updated - updated[-1]
        print(f"width {width}: drift range {change.min():.7f} to {change.max():.7f}", flush=True)
    return potential


def main():
    potential = find_witness()
    if not np.isfinite(potential).all() or np.max(np.abs(potential)) > 1000:
        raise ValueError("invalid witness")
    witness = np.rint(potential.astype(np.float64) * GRID).astype(np.int64)
    upper = int((transition(witness, exact=True) - witness).max())
    print(f"Maximum upper drift: {upper}/{GRID}", flush=True)
    if upper >= 0:
        raise ValueError("drift certificate failed")
    print(json.dumps({"interval": [f"{NUMERATOR}/{DENOMINATOR}", "2/3"]}))


if __name__ == "__main__":
    main()
