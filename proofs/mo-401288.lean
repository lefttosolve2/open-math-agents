import OMAStatements.S_mo_401288
import Mathlib

open Matrix OMA.S_mo_401288

theorem OMA.solution : type_of% @OMA.S_mo_401288.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try (ext i j; fin_cases i <;> fin_cases j <;> norm_num [E, F, H, Matrix.mul_apply, Fin.sum_univ_two])
  intro A h
  simp [Matrix.trace, Fin.sum_univ_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E, F, H] <;> linear_combination h
