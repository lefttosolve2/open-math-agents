import OMAStatements.S_mse_640859
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_640859.main := by
  intro n
  have e1 : 4 ^ (2 * n + 1) = 4 * 16 ^ n := by
    rw [pow_succ, pow_mul, mul_comm]
    norm_num
  have e2 : 3 ^ (n + 2) = 9 * 3 ^ n := by
    rw [pow_add, mul_comm]
    norm_num
  have h16 : ∀ j : ℕ, 16 ^ j % 13 = 3 ^ j % 13 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ, pow_succ]
      omega
  rw [e1, e2]
  have := h16 n
  omega
