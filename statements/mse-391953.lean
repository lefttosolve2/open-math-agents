import Mathlib

/-!
# A nontrivial vanishing combination of u and v makes them parallel

The question: show that if some nontrivial linear combination of vectors `u` and `v` is `0`, then `u` and `v` are parallel. Formalized in `ℝⁿ`; "parallel" is read as one vector being a scalar multiple of the other (which also covers a zero vector).

Source: https://math.stackexchange.com/questions/391953
-/

namespace OMA.S_mse_391953

theorem main : ∀ (n : ℕ) (u v : Fin n → ℝ) (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) → a • u + b • v = 0 → (∃ c : ℝ, u = c • v) ∨ (∃ c : ℝ, v = c • u) := by
  sorry

end OMA.S_mse_391953
