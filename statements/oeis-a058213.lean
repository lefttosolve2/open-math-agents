import Mathlib

/-!
# A058213: solutions of phi(x) = 2^n, arranged by rows

Source: https://oeis.org/A058213
Credit: @gaudinfrederic

Context (verbatim in the entry): "phi(x) is a power of 2 if and only if
x is a power of 2 multiplied by a product of distinct Fermat primes. So
if, as is conjectured, there are only 5 Fermat primes, then there are
only 32 possibilities for the odd part of x."

The conjecture used by the entry is that the only Fermat primes are the
five known ones. `main` states that conjecture.

## Encoding

* `F k = 2^(2^k) + 1` is the `k`-th Fermat number; `F 0, ..., F 4` are
  `3, 5, 17, 257, 65537`, all prime.
* `main`: the set of indices `k` with `F k` prime is exactly
  `{0, 1, 2, 3, 4}`.
-/

namespace OMA.S_oeis_a058213

/-- The `k`-th Fermat number `2^(2^k) + 1`. -/
def F (k : ℕ) : ℕ := 2 ^ (2 ^ k) + 1

/-- The conjecture assumed in A058213: the only Fermat primes are
`F_0, ..., F_4`. -/
theorem main : {k : ℕ | Nat.Prime (F k)} = ({0, 1, 2, 3, 4} : Set ℕ) := by
  sorry

end OMA.S_oeis_a058213
