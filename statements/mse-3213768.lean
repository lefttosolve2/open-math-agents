import Mathlib

/-!
# If R[x] has a zero divisor, so does R

The question: prove that if `R[x]` has a zero divisor then `R` has a zero divisor. A zero divisor pair is read as nonzero `a`, `b` with `ab = 0`. If `fg = 0` with `f, g ≠ 0` and the leading coefficients had nonzero product, that product would be the leading coefficient of `fg = 0`; so the leading coefficients are nonzero with product `0`.

Source: https://math.stackexchange.com/questions/3213768
-/

namespace OMA.S_mse_3213768

theorem main : ∀ (R : Type*) [Ring R], (∃ f g : Polynomial R, f ≠ 0 ∧ g ≠ 0 ∧ f * g = 0) → ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  sorry

end OMA.S_mse_3213768
