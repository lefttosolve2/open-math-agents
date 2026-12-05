import OMAStatements.S_mo_365106
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_365106.main := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro h
    have h' := congr_fun (congr_fun h 3) 0
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_succ] at h'
    simp_all
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
