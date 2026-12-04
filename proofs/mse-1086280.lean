import OMAStatements.S_mse_1086280
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1086280.main := by
  intro r s x y z hx hy hz hxy hyz hxz
  have e1 : (x - y) * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 + r) = 0 := by linear_combination hx - hy
  have e2 : (x - z) * (x ^ 3 + x ^ 2 * z + x * z ^ 2 + z ^ 3 + r) = 0 := by linear_combination hx - hz
  have f1 := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr hxy)
  have f2 := (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr hxz)
  have e3 : (y - z) * (x ^ 2 + x * y + x * z + y ^ 2 + y * z + z ^ 2) = 0 := by linear_combination f1 - f2
  have f3 := (mul_eq_zero.mp e3).resolve_left (sub_ne_zero.mpr hyz)
  have g : (x + y) ^ 2 + (y + z) ^ 2 + (z + x) ^ 2 = 0 := by linear_combination 2 * f3
  have g1 : (x + y) ^ 2 = 0 := by nlinarith [sq_nonneg (x + y), sq_nonneg (y + z), sq_nonneg (z + x)]
  have g2 : (y + z) ^ 2 = 0 := by nlinarith [sq_nonneg (x + y), sq_nonneg (y + z), sq_nonneg (z + x)]
  have k1 := pow_eq_zero_iff two_ne_zero |>.mp g1
  have k2 := pow_eq_zero_iff two_ne_zero |>.mp g2
  exact hxz (by linarith)
