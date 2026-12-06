import Mathlib

/-!
# If AB = B and BA = A, then A² + B² = A + B

The question: `A` and `B` are matrices with `AB = B` and `BA = A`; show `A² + B² = A + B`. Formalized for real `n × n` matrices. `A² = A(BA) = (AB)A = BA = A`, and likewise `B² = B`.

Source: https://math.stackexchange.com/questions/1897455
-/

namespace OMA.S_mse_1897455

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A * B = B → B * A = A → A ^ 2 + B ^ 2 = A + B := by
  sorry

end OMA.S_mse_1897455
