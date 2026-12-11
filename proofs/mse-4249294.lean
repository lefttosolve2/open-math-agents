import OMAStatements.S_mse_4249294
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4249294.main := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have e : (-1 : ℝ) ^ (k + 1) * 2 ^ (2 * (k + 1)) = (-4) ^ (k + 1) := by
      rw [pow_mul, ← mul_pow]
      norm_num
    rw [e]
    ring
