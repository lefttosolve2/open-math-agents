import OMAStatements.S_mo_261128
import Mathlib

open OMA.S_mo_261128

theorem OMA.solution : type_of% @OMA.S_mo_261128.main := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, ?_⟩
  · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
    · decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide
  · refine Or.inl ⟨?_, ?_⟩
    · decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide
