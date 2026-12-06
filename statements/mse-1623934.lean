import Mathlib

/-!
# If xᵀAx = 0 for every x, then A is skew-symmetric

The question: does `xᵀAx = 0` for all `x` imply that `A` is skew-symmetric? Stated for a real `n × n` matrix, proving `Aᵀ = −A`. Taking `x = e_i` gives `A_ii = 0`; taking `x = e_i + e_j` gives `A_ii + A_ij + A_ji + A_jj = 0`, so `A_ji = −A_ij`.

Source: https://math.stackexchange.com/questions/1623934
-/

namespace OMA.S_mse_1623934

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (∀ x : Fin n → ℝ, dotProduct x (A.mulVec x) = 0) → A.transpose = -A := by
  sorry

end OMA.S_mse_1623934
