import OMAStatements.S_mse_2856509
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2856509.main := by
  intro A h
  have h1 := h !![1, 0; 0, 0]
  have h2 := h !![0, 1; 0, 0]
  have e1 := congrFun (congrFun h1 0) 1
  have e2 := congrFun (congrFun h1 1) 0
  have e3 := congrFun (congrFun h2 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
  refine ⟨A 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith
