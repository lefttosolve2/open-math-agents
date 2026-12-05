import OMAStatements.S_mse_1725574
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1725574.main := by
  intro x hx
  rcases lt_or_gt_of_ne hx with h | h
  · rw [div_lt_one_of_neg h]
    have h1 := Real.sin_lt (neg_pos.mpr h)
    rw [Real.sin_neg] at h1
    linarith
  · rw [div_lt_one h]
    exact Real.sin_lt h
