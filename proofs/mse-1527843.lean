import OMAStatements.S_mse_1527843
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1527843.main := by
  intro a b c ha hb hc
  by_contra h
  push_neg at h
  obtain ⟨h1, h2, h3⟩ := h
  have h0 : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hp : 0 < (a * b * c) ^ 2 := by positivity
  have e : a * b * (a * c) * (b * c) = (a * b * c) ^ 2 := by ring
  have h4 : 0 ≤ a * b * (a * c) := mul_nonneg_of_nonpos_of_nonpos h1 h2
  have h5 : a * b * (a * c) * (b * c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h4 h3
  linarith
