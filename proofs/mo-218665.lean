import OMAStatements.S_mo_218665
import Mathlib

open OMA.S_mo_218665

theorem OMA.solution : type_of% @OMA.S_mo_218665.main := by
  intro a b ha hb
  refine ⟨?_, ?_, ?_⟩
  · simp [L, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [L, Matrix.mul_apply, Fin.sum_univ_three]; positivity
  · intro i; fin_cases i <;> simp [L, Fin.sum_univ_three] <;> ring
