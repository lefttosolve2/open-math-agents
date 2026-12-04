import OMAStatements.S_mo_429995

namespace OMA.P_mo_429995
open OMA.S_mo_429995

theorem solution : ∀ n : ℕ, ∀ A P Q : Matrix (Fin n) (Fin n) ℚ,
    Q * P = 1 → ∀ k : ℕ, Matrix.trace (P * A^k * Q) = Matrix.trace (A^k) := by
  intro n A P Q hQP k
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQP, one_mul]

end OMA.P_mo_429995

theorem OMA.solution : type_of% @OMA.S_mo_429995.main := OMA.P_mo_429995.solution
