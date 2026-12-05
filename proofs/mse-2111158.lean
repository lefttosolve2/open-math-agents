import OMAStatements.S_mse_2111158
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2111158.main := by
  refine ⟨⟨1, by norm_num⟩, ?_⟩
  rintro ⟨x, hx⟩
  omega
