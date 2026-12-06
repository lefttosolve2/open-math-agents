import Mathlib

/-!
# If A²B² = I, then B⁻¹A⁻¹ = BA

The question: for square matrices with `A²B² = I`, show that `B⁻¹A⁻¹ = BA`. Stated for real `n × n` matrices. `A⁻¹ = AB²`, so `(AB)(BA) = AB²A = A⁻¹A = I`, hence `B⁻¹A⁻¹ = (AB)⁻¹ = BA`.

Source: https://math.stackexchange.com/questions/1096654
-/

namespace OMA.S_mse_1096654

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A * A * (B * B) = 1 → B⁻¹ * A⁻¹ = B * A := by
  sorry

end OMA.S_mse_1096654
