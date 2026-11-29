import OMAStatements.S_mo_208366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208366.main := by
  refine ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], ?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two]
  · simp [Matrix.det_fin_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 0) 0
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at this
