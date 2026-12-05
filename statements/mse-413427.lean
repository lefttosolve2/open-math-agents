import Mathlib

/-!
# If A is invertible, then AB is similar to BA

The question: let `A` and `B` be `n × n` matrices with `A` invertible. Show that `AB` is similar to `BA`. Formalized for real matrices: there is `P` with invertible determinant and `BA = P⁻¹ (AB) P`; take `P = A`.

Source: https://math.stackexchange.com/questions/413427
-/

namespace OMA.S_mse_413427

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det → ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P.det ∧ B * A = P⁻¹ * (A * B) * P := by
  sorry

end OMA.S_mse_413427
