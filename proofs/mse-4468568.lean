import OMAStatements.S_mse_4468568
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4468568.main := by
  intro a b c ha ha1 hb hb1 hc hc1 h
  have hc' : c = 2 - a - b := by linarith
  subst hc'
  nlinarith [mul_pos (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)) (sub_pos.mpr hc1), mul_nonneg (mul_nonneg ha hb) hc]
