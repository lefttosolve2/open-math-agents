import OMAStatements.S_mse_1812025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1812025.main := by
  intro n A h i j hij
  by_cases hd : IsUnit A.det
  · have hAAt : A * A.transpose = 1 := by
      rw [h]
      exact Matrix.mul_nonsing_inv A hd
    have h1 := congrFun (congrFun hAAt i) j
    rw [Matrix.mul_apply, Matrix.one_apply_ne hij] at h1
    simpa only [Matrix.transpose_apply] using h1
  · have h0 : A = 0 := by
      have hT : A.transpose = 0 := by
        rw [h]
        exact Matrix.nonsing_inv_apply_not_isUnit A hd
      exact Matrix.transpose_eq_zero.mp hT
    simp [h0]
