import OMAStatements.S_mse_4454596
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4454596.main := by
  intro h
  rcases h !![1, 0; 0, 0] (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]) with h1 | h1
  · have := congrFun (congrFun h1 0) 0
    simp at this
  · have := congrFun (congrFun h1 1) 1
    simp at this
