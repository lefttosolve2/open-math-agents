import OMAStatements.S_mse_3095630
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3095630.main := by
  intro a b ha hab
  have h1 := Real.sqrt_pos.mpr ha
  have h2 := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have e1 := Real.sq_sqrt ha.le
  have e2 := Real.sq_sqrt (sub_nonneg.mpr hab.le)
  have h : Real.sqrt b < Real.sqrt a + Real.sqrt (b - a) := by
    rw [Real.sqrt_lt' (add_pos h1 h2)]
    nlinarith [mul_pos h1 h2]
  linarith
