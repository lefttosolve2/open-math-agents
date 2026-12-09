import OMAStatements.S_mse_3609331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3609331.main := by
  intro a b c ha ha1 hb hb1 hc hc1 h
  have hpos : 0 < (1 - a) * (1 - b) * (1 - c) :=
    mul_pos (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)) (sub_pos.mpr hc1)
  rw [ge_iff_le, le_div_iff₀ hpos]
  have hc' : c = 2 - a - b := by linarith
  subst hc'
  nlinarith [mul_nonneg (sub_pos.mpr ha1).le (sq_nonneg (b - (2 - a - b))),
    mul_nonneg (sub_pos.mpr hb1).le (sq_nonneg (a - (2 - a - b))),
    mul_nonneg (sub_pos.mpr hc1).le (sq_nonneg (a - b))]
