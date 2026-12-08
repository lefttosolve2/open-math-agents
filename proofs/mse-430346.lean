import OMAStatements.S_mse_430346
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_430346.main := by
  intro h
  have h0 := Fintype.linearIndependent_iff.1 h ![4, -4, -3] (by
    funext t
    simp [Fin.sum_univ_three]
    linear_combination (-12) * Real.sin_sq_add_cos_sq t)
  have := h0 0
  norm_num at this
