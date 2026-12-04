import OMAStatements.S_mse_1778650
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1778650.main := by
  constructor
  · exact ⟨by norm_num, by decide⟩
  · intro n hn
    obtain ⟨hn0, hn⟩ := hn
    by_contra hlt
    push_neg at hlt
    interval_cases n <;> revert hn <;> decide
