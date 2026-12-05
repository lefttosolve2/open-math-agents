import OMAStatements.S_mo_238894
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_238894.main := by
  intro p hp hp'
  constructor
  · intro i j
    simp only [OMA.S_mo_238894.transition]
    split <;> linarith
  constructor
  · intro i
    fin_cases i <;> simp [OMA.S_mo_238894.transition]
  constructor
  · intro j
    fin_cases j <;> simp [OMA.S_mo_238894.transition] <;> ring
  · simp [Fin.sum_univ_two, OMA.S_mo_238894.transition]
    ring
