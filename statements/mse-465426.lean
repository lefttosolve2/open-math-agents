import Mathlib

/-!
# A³ = A implies A²⁷ = A

The question: if `A^3 = A`, show `A^27 = A`. Formalized for real `n × n` matrices. `A^9 = (A^3)^3 = A^3 = A`, and `A^27 = (A^9)^3 = A^3 = A`.

Source: https://math.stackexchange.com/questions/465426
-/

namespace OMA.S_mse_465426

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A ^ 3 = A → A ^ 27 = A := by
  sorry

end OMA.S_mse_465426
