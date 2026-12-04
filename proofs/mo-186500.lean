import OMAStatements.S_mo_186500
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_186500.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_186500.A]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_186500.B]
  · simp [OMA.S_mo_186500.A, Matrix.det_fin_two_of]
  · simp [OMA.S_mo_186500.B, Matrix.det_fin_two_of]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [OMA.S_mo_186500.B] at h00
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_186500.A, OMA.S_mo_186500.B, Matrix.mul_apply, Fin.sum_univ_two] at h01
