import OMAStatements.S_mo_186500
import Mathlib

open OMA.S_mo_186500

theorem OMA.solution : type_of% @OMA.S_mo_186500.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [B]
  · norm_num [A, Matrix.det_fin_two]
  · norm_num [B, Matrix.det_fin_two]
  · intro h
    have h' := congrFun (congrFun h 0) 0
    norm_num [B] at h'
  · intro h
    have h' := congrFun (congrFun h 0) 1
    norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_succ] at h'