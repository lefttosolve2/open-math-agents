import OMAStatements.S_mo_75039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_75039.main := by
  constructor
  · intro i k hi hi' hk hk' h
    interval_cases i <;> interval_cases k <;> norm_num at *
  · exact ⟨4, 5, by decide⟩
