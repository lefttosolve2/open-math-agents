import Mathlib

/-!
# The image of a convex set under a linear map is convex

The question asks for a proof that if `S ⊆ ℝⁿ` is convex and `T : ℝⁿ → ℝᵐ` is linear then `{T x | x ∈ S}` is convex.
Formalized here: for a convex set `S` in `Fin n → ℝ` and a real linear map `T` to `Fin m → ℝ`, `T '' S` is convex.

Source: https://math.stackexchange.com/questions/1552749
-/

namespace OMA.S_mse_1552749

theorem main : ∀ (n m : ℕ) (S : Set (Fin n → ℝ)) (T : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)), Convex ℝ S → Convex ℝ (T '' S) := by
  sorry

end OMA.S_mse_1552749
