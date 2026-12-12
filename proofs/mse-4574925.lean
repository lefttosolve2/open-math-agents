import OMAStatements.S_mse_4574925
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4574925.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have e1 : 3 ^ (2 * (k + 1) + 2) = 3 ^ (2 * k + 2) * 9 := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by ring, pow_add]
      norm_num
    have e2 : 2 ^ (6 * (k + 1) + 1) = 2 ^ (6 * k + 1) * 64 := by
      rw [show 6 * (k + 1) + 1 = (6 * k + 1) + 6 by ring, pow_add]
      norm_num
    rw [e1, e2]
    omega
