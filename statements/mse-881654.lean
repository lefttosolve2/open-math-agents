import Mathlib

/-!
# The determinant of the adjugate of a singular matrix

The question asks why `det(adj A) = 0` when `det A = 0`.
Formalized here: for a field `K`, `n ≥ 2` and an `n × n` matrix `A` with `det A = 0`, `det (adjugate A) = 0`.

Source: https://math.stackexchange.com/questions/881654
-/

namespace OMA.S_mse_881654

theorem main : ∀ (n : ℕ) (K : Type) [Field K] (A : Matrix (Fin n) (Fin n) K), 2 ≤ n → A.det = 0 → (Matrix.adjugate A).det = 0 := by
  sorry

end OMA.S_mse_881654
