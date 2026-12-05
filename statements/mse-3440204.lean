import Mathlib

/-!
# The product of continuous functions is continuous

The question asks for a proof via the sequential definition that a product of continuous functions is continuous.
Formalized here: `x ↦ f x * g x` is continuous when `f` and `g` are.

Source: https://math.stackexchange.com/questions/3440204
-/

namespace OMA.S_mse_3440204

theorem main : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → Continuous (fun x => f x * g x) := by
  sorry

end OMA.S_mse_3440204
