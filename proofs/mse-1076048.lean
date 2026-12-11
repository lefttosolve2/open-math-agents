import OMAStatements.S_mse_1076048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1076048.main := by
  intro h
  have h1 := h (!![0, 1; -1, 0]) (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have h2 := congrFun (congrFun h1 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at h2
  all_goals norm_num at h2
