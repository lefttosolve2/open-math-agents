import OMAStatements.S_mo_275035
import Mathlib

open OMA.S_mo_275035

theorem OMA.solution : type_of% @OMA.S_mo_275035.main := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    refine ⟨?_, ?_⟩ <;>
    simp [sigma, delta, eps, Fin.sum_univ_three] <;> ring_nf
