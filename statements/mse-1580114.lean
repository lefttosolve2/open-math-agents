import Mathlib

/-!
# Squared 2-norm is at most 1-norm times infinity-norm

The question asks to prove `‖x‖₂² ≤ ‖x‖₁ ‖x‖∞`.
Formalized here for `x : Fin n → ℝ`, with `‖x‖∞ = ⨆ i, |x i|`.

Source: https://math.stackexchange.com/questions/1580114
-/

namespace OMA.S_mse_1580114

theorem main : ∀ (n : ℕ) (x : Fin n → ℝ), ∑ i, x i ^ 2 ≤ (∑ i, |x i|) * ⨆ i, |x i| := by
  sorry

end OMA.S_mse_1580114
