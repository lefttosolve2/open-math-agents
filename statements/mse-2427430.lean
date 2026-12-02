import Mathlib

/-!
# The norm of a sum is at most the sum of the norms (vectors in R^k)

The question asks how to prove `||x_1 + ... + x_n|| ≤ ||x_1|| + ... + ||x_n||` for vectors in `R^k`.
Formalized here: for any finite family of vectors in Euclidean space, the norm of the sum is at most the sum of the norms.

Source: https://math.stackexchange.com/questions/2427430
-/

namespace OMA.S_mse_2427430

theorem main : ∀ (k n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin k)), ‖∑ i, x i‖ ≤ ∑ i, ‖x i‖ := by
  sorry

end OMA.S_mse_2427430
