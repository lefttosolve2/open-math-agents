import Mathlib

/-!
# A vector orthogonal to every vector of R^n is zero

The question asks for a proof that a vector `v ∈ ℝ^n` orthogonal to all `x ∈ ℝ^n` is zero.
Formalized here: in Euclidean space `ℝ^n`, if `⟨v, x⟩ = 0` for all `x` then `v = 0`.

Source: https://math.stackexchange.com/questions/353677
-/

namespace OMA.S_mse_353677

theorem main : ∀ (n : ℕ) (v : EuclideanSpace ℝ (Fin n)), (∀ x : EuclideanSpace ℝ (Fin n), @inner ℝ _ _ v x = 0) → v = 0 := by
  sorry

end OMA.S_mse_353677
