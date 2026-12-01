import OMAStatements.S_mo_485162
import Mathlib

open OMA.S_mo_485162

theorem OMA.solution : type_of% @OMA.S_mo_485162.main := by
  have step (n : ℕ) : B (n+1) = 2 * (2*(n:ℚ)+1) * B n / ((n:ℚ)+1) := by
    apply (eq_div_iff (by positivity)).2
    rw [mul_comm]
    change ((n:ℚ)+1) * ((n+1).centralBinom:ℚ) = 2 * (2*(n:ℚ)+1) * (n.centralBinom:ℚ)
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  constructor
  · intro n
    rw [step n, step (2*n)]
    push_cast
    field_simp <;> ring
  · intro n k
    rw [step n, step (n+k)]
    push_cast
    field_simp <;> ring
