import OMAStatements.S_mse_2619258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2619258.main := by
  intro n A hA hrow i
  have hv : A.mulVec (1 : Fin n → ℝ) = 1 := by
    funext k
    first
    | (simp [Matrix.mulVec_one, hrow k]; done)
    | (simp [Matrix.mulVec, dotProduct, hrow k]; done)
    | (simp [Matrix.mulVec, Matrix.dotProduct, hrow k]; done)
  have h2 : A⁻¹.mulVec (1 : Fin n → ℝ) = 1 := by
    calc A⁻¹.mulVec (1 : Fin n → ℝ) = A⁻¹.mulVec (A.mulVec (1 : Fin n → ℝ)) := by rw [hv]
      _ = (A⁻¹ * A).mulVec (1 : Fin n → ℝ) := by rw [Matrix.mulVec_mulVec]
      _ = 1 := by rw [Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
  have h3 := congrFun h2 i
  first
  | simpa [Matrix.mulVec_one] using h3
  | simpa [Matrix.mulVec, dotProduct] using h3
  | simpa [Matrix.mulVec, Matrix.dotProduct] using h3
