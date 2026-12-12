import Mathlib

/-!
# If (AB)ᵀ + B⁻¹A = 0 for real 3 × 3 matrices, then A is singular

The question: `A` and `B` are real `3 × 3` matrices with `(AB)ᵀ + B⁻¹A = 0`; without assuming `B` orthogonal, prove `A` is singular. `B` is invertible since `B⁻¹` appears. Then `B(AB)ᵀ = −A`, so `det(B)² det A = −det A`, and `det(B)² + 1 > 0` forces `det A = 0`.

Source: https://math.stackexchange.com/questions/2963019
-/

namespace OMA.S_mse_2963019

theorem main : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, IsUnit B.det → (A * B).transpose + B⁻¹ * A = 0 → A.det = 0 := by
  sorry

end OMA.S_mse_2963019
