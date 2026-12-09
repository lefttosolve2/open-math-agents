import OMAStatements.S_mse_1261560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1261560.main := by
  intro a b c d e f
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.det_fin_two_of]
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp at h01
    linear_combination -h01
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination -h | linear_combination h
