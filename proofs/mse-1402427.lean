import OMAStatements.S_mse_1402427
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1402427.main := by
  intro x y z h
  have hx : (x - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x - 1), sq_nonneg y, sq_nonneg (z - 1)]
  have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg (x - 1), sq_nonneg y, sq_nonneg (z - 1)]
  have hz : (z - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x - 1), sq_nonneg y, sq_nonneg (z - 1)]
  have hx' : x - 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp hx
  have hy' : y = 0 := (pow_eq_zero_iff two_ne_zero).mp hy
  have hz' : z - 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp hz
  have e1 : x = 1 := by linarith
  have e3 : z = 1 := by linarith
  rw [e1, hy', e3]
  norm_num
