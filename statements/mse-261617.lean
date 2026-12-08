import Mathlib

/-!
# A = (1/9)[[−7,4,4],[4,−1,8],[4,8,−1]] is the rotation by π about the axis (1,2,2)

The question: prove that `A = (1/9)[[−7,4,4],[4,−1,8],[4,8,−1]]` is a rotation and find its axis and angle. Stated: `AᵀA = I`, `det A = 1`, `A(1,2,2)ᵀ = (1,2,2)ᵀ`, and `A = 2uuᵀ − I` for the unit vector `u = (1,2,2)/3`, i.e. `A` is the rotation by angle `π` about the axis spanned by `(1,2,2)` (Rodrigues' formula at `θ = π`; equivalently `tr A = −1 = 1 + 2 cos θ`). The entries of `A` are written as fractions.

Source: https://math.stackexchange.com/questions/261617
-/

namespace OMA.S_mse_261617

theorem main : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, A = !![-7 / 9, 4 / 9, 4 / 9; 4 / 9, -1 / 9, 8 / 9; 4 / 9, 8 / 9, -1 / 9] → A.transpose * A = 1 ∧ A.det = 1 ∧ Matrix.mulVec A ![1, 2, 2] = ![1, 2, 2] ∧ A = (2 / 9 : ℝ) • Matrix.vecMulVec ![1, 2, 2] ![1, 2, 2] - 1 ∧ A.trace = 1 + 2 * Real.cos Real.pi := by
  sorry

end OMA.S_mse_261617
