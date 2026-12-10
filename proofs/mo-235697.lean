import OMAStatements.S_mo_235697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235697.main := by
  refine ⟨by norm_num [abs_of_nonneg, abs_of_nonpos], by norm_num, ?_, by norm_num [abs_of_nonneg],
    by norm_num [abs_of_nonneg], by norm_num [abs_of_nonneg], by norm_num⟩
  intro c r h1 h2
  rw [abs_le] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

