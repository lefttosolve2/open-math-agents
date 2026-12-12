import Mathlib

/-!
# f > 0 on the rationals does not give f > 0 on the reals

The question asks whether a continuous `f : R → R` with `f(x) > 0` for every rational `x` has `f(x) > 0` for all real `x`. It does not.
Formalized here: the claim fails, with the witness `f(x) = (x - √2)^2`.

Source: https://math.stackexchange.com/questions/2928029
-/

namespace OMA.S_mse_2928029

theorem main : ¬ ∀ f : ℝ → ℝ, Continuous f → (∀ q : ℚ, 0 < f q) → ∀ x : ℝ, 0 < f x := by
  sorry

end OMA.S_mse_2928029
