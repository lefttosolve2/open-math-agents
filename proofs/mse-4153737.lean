import OMAStatements.S_mse_4153737
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4153737.main := by
  intro h
  have h1 := (h !![0, 1; 0, 0] !![0, -1; 0, 0] !![1, 0; 0, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])).1
  have h2 := congrFun (congrFun h1 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h2
