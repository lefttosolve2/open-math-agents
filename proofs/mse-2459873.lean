import OMAStatements.S_mse_2459873
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2459873.main := by
  intro a b ha hb h
  have h1 : Real.sqrt (a + b) ^ 2 = (Real.sqrt a + Real.sqrt b) ^ 2 := by rw [h]
  rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] at h1
  have h2 : 0 < Real.sqrt a * Real.sqrt b := mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)
  nlinarith
