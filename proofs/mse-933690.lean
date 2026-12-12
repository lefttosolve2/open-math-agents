import OMAStatements.S_mse_933690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_933690.main := by
  intro X
  constructor
  · intro h
    refine ⟨X 0 0, X 1 0, ?_⟩
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · rintro ⟨m, n, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
