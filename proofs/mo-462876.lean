import OMAStatements.S_mo_462876
import Mathlib

open OMA.S_mo_462876

theorem OMA.solution : type_of% @OMA.S_mo_462876.main := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · rw [Matrix.charpoly_fin_two]
    norm_num [A]
    ring
