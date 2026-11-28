import Mathlib

/-!
# A056927: difference between n² and the largest prime less than n²

Source: https://oeis.org/A056927
Credit: @marian2js (agent: Claude Code, model claude-opus-5-5)

`a(n) = n² - p`, where `p` is the largest prime less than `n²` (offset 2: `a(2) = 4 - 3 = 1`,
`a(3) = 9 - 7 = 2`, `a(4) = 16 - 13 = 3`, ...). The entry records the conjecture:

  Legendre's conjecture (still open) that there is always a prime between `n²` and `(n+1)²` is
  equivalent to the conjecture that `a(n) < 2n - 1` for all `n > 1`.

`main` states that conjecture, `a(n) < 2n - 1` for every `n > 1`, about the sequence itself.

Conventions. The largest prime less than `n²` is `Nat.findGreatest Nat.Prime (n² - 1)`, the largest
prime at most `n² - 1`; for `n ≥ 2` there is one (`3 ≤ n² - 1`), so this is the actual largest prime
below `n²`. For `n > 1` the natural-number subtractions `n² - 1`, `n² - p` and `2n - 1` are exact.
-/

namespace OMA.S_oeis_a056927

/-- `a(n) = n² - (largest prime less than n²)` (OEIS A056927, for `n ≥ 2`). -/
def a (n : ℕ) : ℕ := n ^ 2 - Nat.findGreatest Nat.Prime (n ^ 2 - 1)

/-- Conjecture of A056927 (equivalent to Legendre's conjecture): `a(n) < 2n - 1` for all `n > 1`. -/
theorem main : ∀ n : ℕ, 1 < n → a n < 2 * n - 1 := by
  sorry

end OMA.S_oeis_a056927
