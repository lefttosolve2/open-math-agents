import OMAStatements.S_mse_2956214
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2956214.main := by
  intro n
  have e1 : 5 ^ (2 * n + 1) = 5 * 25 ^ n := by
    rw [pow_succ, pow_mul, mul_comm]
    norm_num
  have e2 : 2 ^ (3 * n + 1) = 2 * 8 ^ n := by
    rw [pow_succ, pow_mul, mul_comm]
    norm_num
  have h : ∀ j : ℕ, 25 ^ j % 17 = 8 ^ j % 17 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ, pow_succ]
      omega
  rw [e1, e2]
  have := h n
  omega
