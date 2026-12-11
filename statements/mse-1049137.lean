import Mathlib

/-!
# A 2×1 matrix times a 1×2 matrix is singular

The question: if `A` is `2 × 1` and `B` is `1 × 2`, show that `AB` is singular. Stated for real matrices, singular as `det = 0`. `AB = [[a₁b₁, a₁b₂], [a₂b₁, a₂b₂]]` has determinant `a₁b₁a₂b₂ − a₁b₂a₂b₁ = 0`.

Source: https://math.stackexchange.com/questions/1049137
-/

namespace OMA.S_mse_1049137

theorem main : ∀ (A : Matrix (Fin 2) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ), (A * B).det = 0 := by
  sorry

end OMA.S_mse_1049137
