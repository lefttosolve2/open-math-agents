import Mathlib

/-!
# A087556: a(n) = smallest prime that is the concatenation of two numbers
whose sum is n

Source: https://oeis.org/A087556
Credit: @gaudinfrederic

In the entry: "a(3k) = 0. Conjecture: No other term is zero."

Conjecture formalized here: `a n = 0 ↔ 3 ∣ n`, the conjunction of the stated
fact `a (3 * k) = 0` and the conjecture that no other term is zero.

## Encoding

* `concat x y` is the decimal concatenation of `x` and `y` (both `≥ 1`):
  `x * 10 ^ (number of decimal digits of y) + y`. Both orders count, since
  `(x, y)` ranges over all ordered pairs of positive integers with `x + y = n`.
* `a n` is the least prime of that form, `0` if none (`sInf` of the empty
  set), exactly as the entry defines it.
* Offset `2`: the OEIS data starts at `n = 2` (`a 2 = 11`, `a 3 = 0`,
  `a 4 = 13`, ...), so `main` is quantified for `n ≥ 2`.
-/

namespace OMA.S_oeis_a087556

/-- The decimal concatenation of `x` and `y` for `y ≥ 1`. -/
def concat (x y : ℕ) : ℕ := x * 10 ^ (Nat.digits 10 y).length + y

/-- `a n`: the smallest prime concatenation of two positive integers summing
to `n`, `0` if none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x + y = n ∧ p = concat x y}

/-- The conjecture on A087556: `a n` vanishes exactly on the multiples of `3`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → (a n = 0 ↔ 3 ∣ n) := by
  sorry

end OMA.S_oeis_a087556
