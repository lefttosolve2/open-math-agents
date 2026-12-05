import OMAStatements.S_mse_3797936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3797936.main := by
  intro n
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self n
  have e : 2 * (n ^ 2 + n) = 4 * j := by nlinarith [hj]
  rw [Nat.ModEq, e, pow_mul, Nat.pow_mod]
  norm_num
