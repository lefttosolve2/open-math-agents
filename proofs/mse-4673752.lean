import OMAStatements.S_mse_4673752
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4673752.main := by
  intro a b c d h1 h2 h3
  have hM : !![a, b; c, d] * !![a, c; b, d] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination h1 | linear_combination h2 | linear_combination h3
  have hM' := mul_eq_one_comm.mp hM
  have e00 := congrFun (congrFun hM' 0) 0
  have e01 := congrFun (congrFun hM' 0) 1
  have e11 := congrFun (congrFun hM' 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11
  exact ⟨by linear_combination e00, by linear_combination e11, by linear_combination e01⟩
