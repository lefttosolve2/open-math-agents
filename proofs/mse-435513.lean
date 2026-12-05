import OMAStatements.S_mse_435513
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_435513.main := by
  intro a b h
  have ha : Real.sin a = 1 := by linarith [Real.sin_le_one a, Real.sin_le_one b]
  have hb : Real.sin b = 1 := by linarith [Real.sin_le_one a, Real.sin_le_one b]
  have hca : Real.cos a = 0 := by
    have e := Real.sin_sq_add_cos_sq a
    rw [ha] at e
    exact (pow_eq_zero_iff two_ne_zero).mp (by linarith)
  have hcb : Real.cos b = 0 := by
    have e := Real.sin_sq_add_cos_sq b
    rw [hb] at e
    exact (pow_eq_zero_iff two_ne_zero).mp (by linarith)
  rw [Real.sin_add, hca, hcb]
  ring
