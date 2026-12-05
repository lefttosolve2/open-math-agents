import OMAStatements.S_mo_429995
open OMA.S_mo_429995
namespace OMAAux_S_mo_429995

theorem main_aux : ∀ n : ℕ, ∀ A P Q : Matrix (Fin n) (Fin n) ℚ,
    Q * P = 1 → ∀ k : ℕ, Matrix.trace (P * A^k * Q) = Matrix.trace (A^k)  := by
  intro n A P Q h k
  rw [Matrix.trace_mul_cycle, h, one_mul]
end OMAAux_S_mo_429995

theorem OMA.solution : type_of% @OMA.S_mo_429995.main := by exact @OMAAux_S_mo_429995.main_aux
