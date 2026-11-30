import OMAStatements.S_mo_212276
import Mathlib

open OMA.S_mo_212276 in
theorem OMA.solution : type_of% @OMA.S_mo_212276.main := by
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro a b c d h1 h2 h3 h4 h5 h6
    revert h1 h2 h3 h4 h5 h6
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
