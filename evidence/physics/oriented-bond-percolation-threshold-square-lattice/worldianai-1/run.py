"""Matrix-free Collatz–Wielandt certificate for Couronné's model."""
import json
import numpy as np

WIDTH = 17
NUMERATOR, DENOMINATOR = 6369, 10000
P = NUMERATOR / DENOMINATOR
Q2 = DENOMINATOR**2
PAIR = np.array([[0, NUMERATOR * DENOMINATOR],
                 [NUMERATOR * DENOMINATOR, Q2 - (DENOMINATOR-NUMERATOR)**2]])
LEFT_INDEX = np.arange(2**(WIDTH-1)) >> (WIDTH-2)


def contract(vector, right, exact):
    """Integrate successor bits right to left, retaining one parent bit."""
    denominator = Q2 if exact else 1
    probabilities = PAIR if exact else PAIR / Q2

    def mix(zero, one, probability):
        total = (denominator-probability)*zero + probability*one
        return (total+denominator-1)//denominator if exact else total

    current = vector.reshape(-1, 2, 1)
    if right:
        current = np.stack((current[:, 0], mix(current[:, 0], current[:, 1],
                                               probabilities[1, 0])), axis=1)
        remaining = WIDTH-2
        current = current.reshape(-1, 2, 2, 1)
    else:
        current = np.repeat(current, 2, axis=2).reshape(-1, 2, 2, 1)
        remaining = WIDTH-1

    for j in range(remaining):
        out = mix(current[:, 0, None, :, :], current[:, 1, None, :, :],
                  probabilities[None, :, :, None])
        if j+1 < remaining:
            current = out.reshape(-1, 2, 2, out.shape[-1]*2)

    return out.reshape(-1) if right else out[0, 1].reshape(-1)


def main():
    vector = np.ones(2**(WIDTH-1))
    for _ in range(320):
        moved = P * (contract(vector, False, False)
                     + (1-P*LEFT_INDEX)*contract(vector, True, False))
        vector = moved/moved.max()

    # Float arithmetic only proposes a witness. Integer arithmetic verifies it.
    scale = 10**8
    witness = np.maximum(1, np.rint(scale*vector).astype(np.int64))
    if not np.all((0 < witness) & (witness <= scale)):
        raise ArithmeticError("Witness out of certified integer range")
    up = contract(witness, False, True)
    right = contract(witness, True, True)
    upper = (NUMERATOR * DENOMINATOR * up
             + NUMERATOR * (DENOMINATOR-NUMERATOR*LEFT_INDEX) * right)
    if not np.all(upper < Q2*witness):
        raise ArithmeticError("Strict Collatz–Wielandt check failed")
    print(json.dumps({"interval": ["0.6369", "2/3"]}))


if __name__ == "__main__":
    main()
