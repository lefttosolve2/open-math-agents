import Mathlib

/-!
# Two singular 2 × 2 real matrices with an invertible sum

The question: for `A, B ∈ M₂(ℝ)`, give an example showing that `A + B` can be invertible when `A` and `B` are both non-invertible. The example is `A = diag(1, 0)`, `B = diag(0, 1)`: both have determinant `0`, and `A + B = I` has determinant `1`.

Source: https://math.stackexchange.com/questions/406314
-/

namespace OMA.S_mse_406314

theorem main : ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A.det = 0 ∧ B.det = 0 ∧ (A + B).det ≠ 0 := by
  sorry

end OMA.S_mse_406314
