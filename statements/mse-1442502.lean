import Mathlib

/-!
# If every continuous function on X ⊆ ℝ is bounded then X is compact

The question asks for a proof that if every continuous function on `X ⊆ ℝ` is bounded then `X` is compact.
Formalized here: for `X : Set ℝ`, if every `f : ℝ → ℝ` continuous on `X` is bounded on `X`, then `X` is compact.

Source: https://math.stackexchange.com/questions/1442502
-/

namespace OMA.S_mse_1442502

theorem main : ∀ X : Set ℝ, (∀ f : ℝ → ℝ, ContinuousOn f X → ∃ M : ℝ, ∀ x ∈ X, |f x| ≤ M) → IsCompact X := by
  sorry

end OMA.S_mse_1442502
