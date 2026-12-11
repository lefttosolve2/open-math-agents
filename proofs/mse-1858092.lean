import OMAStatements.S_mse_1858092
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1858092.main := by
  intro n S T P d hP hS hST
  have hT : T = (1 / 5 : ℝ) • (1 - S) := by
    rw [← hST]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  refine ⟨fun i => (1 / 5 : ℝ) * (1 - d i), ?_⟩
  rw [hT, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.nonsing_inv_mul P hP, hS]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring
