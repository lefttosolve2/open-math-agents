import OMAStatements.S_mse_1016056
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1016056.main := by
  intro w h
  have h1 : 1 - w ≠ 0 := by
    intro h0
    have hw : w = 1 := by linear_combination -h0
    rw [hw] at h
    norm_num at h
  rw [div_eq_iff h1]
  linear_combination h
