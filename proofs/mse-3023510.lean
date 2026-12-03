import OMAStatements.S_mse_3023510
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3023510.main := by
  refine ⟨13, ⟨by norm_num⟩, by norm_num, ?_⟩
  rw [Polynomial.dvd_iff_isRoot]
  simp [Polynomial.IsRoot] <;> decide
