import Mathlib

/-!
# If A and A + B are invertible and B ≠ 0, then BA⁻¹B ≠ −B

The question: let `A, B` be real `n × n` matrices with `A` invertible, `B ≠ 0` and `A + B` invertible; prove `BA⁻¹B ≠ −B`. If `BA⁻¹B = −B`, then `(A + B)A⁻¹B = B + BA⁻¹B = 0`, so `A⁻¹B = 0` and `B = 0`.

Source: https://math.stackexchange.com/questions/913935
-/

namespace OMA.S_mse_913935

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det → IsUnit (A + B).det → B ≠ 0 → B * A⁻¹ * B ≠ -B := by
  sorry

end OMA.S_mse_913935
