import OMAStatements.S_mse_3240052
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3240052.main := by
  intro m
  constructor
  · intro h
    have h3 := h 3
    refine ⟨?_, by nlinarith⟩
    by_contra hm
    push_neg at hm
    have hw : 1 / m < 0 := div_neg_of_pos_of_neg one_pos hm
    have hm1 : m * (1 / m) = 1 := mul_one_div_cancel hm.ne
    have e : m * (5 - 1 / m) ^ 2 - 6 * m * (5 - 1 / m) + 5 * m + 1 = -3 + 1 / m := by
      linear_combination (1 / m - 4) * hm1
    have := h (5 - 1 / m)
    linarith
  · rintro ⟨h0, h1⟩ x
    nlinarith [mul_nonneg h0 (sq_nonneg (x - 3))]
