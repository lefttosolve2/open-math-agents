import OMAStatements.S_mse_2642314
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2642314.main := by
  intro n
  have e1 : 2 ^ (5 * n + 1) = 2 * 32 ^ n := by
    rw [pow_succ, pow_mul, mul_comm]
    norm_num
  have e2 : 5 ^ (n + 2) = 25 * 5 ^ n := by
    rw [pow_add, mul_comm]
    norm_num
  have h : ∀ j : ℕ, 32 ^ j % 27 = 5 ^ j % 27 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ, pow_succ]
      omega
  rw [e1, e2]
  have := h n
  omega
