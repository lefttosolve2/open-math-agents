import OMAStatements.S_mse_3296776
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3296776.main := by
  intro n A B h
  have e1 : B = A * ((1 / 3 : ℝ) • (B - (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
    rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul, mul_one, h]
    module
  have e2 : A = ((1 / 2 : ℝ) • (A - (3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) * B := by
    rw [Matrix.smul_mul, sub_mul, Matrix.smul_mul, one_mul, h]
    module
  apply le_antisymm
  · calc A.rank = (((1 / 2 : ℝ) • (A - (3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) * B).rank := by rw [← e2]
      _ ≤ B.rank := Matrix.rank_mul_le_right _ _
  · calc B.rank = (A * ((1 / 3 : ℝ) • (B - (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)))).rank := by rw [← e1]
      _ ≤ A.rank := Matrix.rank_mul_le_left _ _
