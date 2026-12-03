import OMAStatements.S_mse_1594223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1594223.main := by
  intro x h
  have h' : 198 * x = x ^ 2 + 1 := by
    have h2 := h
    rw [eq_div_iff (by norm_num)] at h2
    linarith
  have hx0 : 0 < x := by nlinarith [sq_nonneg x]
  constructor
  · nlinarith [pow_pos hx0 2]
  · by_contra hc
    push_neg at hc
    nlinarith [hc]
