import Mathlib

/-!
# (AB − BA)² commutes with every 2×2 matrix

The question: show that for `2 × 2` matrices `A`, `B`, the matrix `(AB − BA)²` commutes with all `2 × 2` matrices. Real entries are used. `AB − BA` has trace zero, so its square is a scalar matrix; the proof compares entries.

Source: https://math.stackexchange.com/questions/2625217
-/

namespace OMA.S_mse_2625217

theorem main : ∀ A B C : Matrix (Fin 2) (Fin 2) ℝ, (A * B - B * A) ^ 2 * C = C * (A * B - B * A) ^ 2 := by
  sorry

end OMA.S_mse_2625217
