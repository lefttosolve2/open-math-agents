import OMAStatements.S_mo_218665
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218665.main := by
  intro a b ha hb
  have h : (OMA.S_mo_218665.L a b * OMA.S_mo_218665.L a b) 0 2 = a * b := by
    simp [OMA.S_mo_218665.L, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨h, by rw [h]; positivity, ?_⟩
  intro i
  fin_cases i <;> simp [OMA.S_mo_218665.L, Fin.sum_univ_three] <;> ring
