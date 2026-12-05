import Mathlib

/-!
# Functions with the same derivative differ by a constant

The question asks for a proof that two functions with the same derivative are equal up to a constant.
Formalized here: for differentiable `f, g : ℝ → ℝ` with `f' = g'`, there is `c` with `f x = g x + c` for all `x`.

Source: https://math.stackexchange.com/questions/130970
-/

namespace OMA.S_mse_130970

theorem main : ∀ f g : ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ g → (∀ x, deriv f x = deriv g x) →
    ∃ c : ℝ, ∀ x, f x = g x + c := by
  sorry

end OMA.S_mse_130970
