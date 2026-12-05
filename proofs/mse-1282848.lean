import OMAStatements.S_mse_1282848
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1282848.main := by
  intro x y h
  by_contra hc
  push_neg at hc
  apply h
  have hx2 : x ^ 2 = 0 := by nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  have hy2 : y ^ 2 = 0 := by nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  exact ⟨pow_eq_zero_iff two_ne_zero |>.mp hx2, pow_eq_zero_iff two_ne_zero |>.mp hy2⟩
