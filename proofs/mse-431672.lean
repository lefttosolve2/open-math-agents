import OMAStatements.S_mse_431672
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_431672.main := by
  refine ⟨!![0, 0; 0, -1], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · intro h
    have h1 := congrFun (congrFun h 1) 1
    simp at h1
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    simp at h1
