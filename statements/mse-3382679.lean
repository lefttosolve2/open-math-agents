import Mathlib

/-!
# Square matrices A, B commute iff (A − B)(A + B) = A² − B²

The question: prove or disprove that square matrices `A` and `B` commute if and only if `(A − B)(A + B) = A² − B²`. It is true; stated for `n × n` matrices over any field. `(A − B)(A + B) = A² − B² + (AB − BA)`.

Source: https://math.stackexchange.com/questions/3382679
-/

namespace OMA.S_mse_3382679

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K), A * B = B * A ↔ (A - B) * (A + B) = A ^ 2 - B ^ 2 := by
  sorry

end OMA.S_mse_3382679
