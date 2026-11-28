import OMAStatements.S_oeis_a081739
import Mathlib

/-!
# A081739: the two expressions for the sequence agree

Write `N` for the numerator of the Bernoulli number `B(2^(n+1))`. The two definitions are

* `a(n) = -(N + 1) / 2ⁿ`, and
* `b(n) = (2ⁿ - 1 - N) / 2ⁿ`.

Then `b(n) - 1 = (2ⁿ - 1 - N - 2ⁿ) / 2ⁿ = -(N + 1) / 2ⁿ = a(n)`; this uses only `2ⁿ ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a081739.main := by
  intro n _
  unfold OMA.S_oeis_a081739.a OMA.S_oeis_a081739.b
  -- clear the common denominator 2ⁿ, which is nonzero
  have h : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp
  ring
