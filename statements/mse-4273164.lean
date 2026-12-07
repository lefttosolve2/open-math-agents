import Mathlib

/-!
# Every real x is the supremum of the rationals below it

The question: for `x ∈ ℝ` and `S = {q ∈ ℚ : q < x}`, prove `x = sup S`. `x` bounds `S` above, and any `b < x` is beaten by a rational strictly between `b` and `x`.

Source: https://math.stackexchange.com/questions/4273164
-/

namespace OMA.S_mse_4273164

theorem main : ∀ x : ℝ, sSup {y : ℝ | ∃ q : ℚ, (q : ℝ) < x ∧ y = q} = x := by
  sorry

end OMA.S_mse_4273164
