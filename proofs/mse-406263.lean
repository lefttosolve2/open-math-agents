import OMAStatements.S_mse_406263
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_406263.main := by
  intro α
  have h : Matrix.transpose (!![Real.cos α, -Real.sin α; Real.sin α, Real.cos α]) * !![Real.cos α, -Real.sin α; Real.sin α, Real.cos α] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      nlinarith [Real.sin_sq_add_cos_sq α]
  exact (Matrix.inv_eq_left_inv h).symm
