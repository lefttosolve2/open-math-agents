import Mathlib

/-!
# Commuting invertible matrices have commuting inverses

The question asks whether, if invertible matrices `A, B` commute, their inverses commute, via
`(B⁻¹A⁻¹)⁻¹ = (A⁻¹B⁻¹)⁻¹`.
Formalized here: for `n × n` real matrices with nonzero determinant and `A * B = B * A`, `A⁻¹ * B⁻¹ = B⁻¹ * A⁻¹`.

Source: https://math.stackexchange.com/questions/2891280
-/

namespace OMA.S_mse_2891280

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det → IsUnit B.det → A * B = B * A → A⁻¹ * B⁻¹ = B⁻¹ * A⁻¹ := by
  sorry

end OMA.S_mse_2891280
