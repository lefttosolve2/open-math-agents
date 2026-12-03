import OMAStatements.S_mo_218665
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218665.main := by
  intro a b ha hb
  refine ⟨?_, ?_, ?_⟩
  · simp [OMA.S_mo_218665.L, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [OMA.S_mo_218665.L, Matrix.mul_apply, Fin.sum_univ_three]
    positivity
  · intro i
    fin_cases i <;> simp [OMA.S_mo_218665.L, Fin.sum_univ_three]
