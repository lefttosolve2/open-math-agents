import Mathlib

/-!
# A continuous function from R to Z is constant

The question asks to show that a continuous `f : ℝ → ℤ` is constant.
Formalized here: `f x = f y` for all real `x, y`.

Source: https://math.stackexchange.com/questions/2285706
-/

namespace OMA.S_mse_2285706

theorem main : ∀ f : ℝ → ℤ, Continuous f → ∀ x y : ℝ, f x = f y := by
  sorry

end OMA.S_mse_2285706
