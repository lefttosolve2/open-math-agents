import OMAStatements.S_mse_2044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2044.main := by
  rintro ⟨f, h⟩
  have h0 := h 0
  have h1 := abs_nonneg (f 0)
  norm_num at h0
  linarith
