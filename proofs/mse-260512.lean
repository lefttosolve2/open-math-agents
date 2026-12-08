import OMAStatements.S_mse_260512
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_260512.main := by
  rintro ⟨A, h⟩
  rw [mul_sub, mul_one, mul_smul_comm] at h
  have h2 : A * A = (1 / 2 : ℝ) • (A - 1) := by
    have h3 : (2 : ℝ) • (A * A) = A - 1 := by
      rw [← h]
      abel
    rw [← h3, smul_smul]
    norm_num
  have key : ((4 : ℝ) • A - 1) * ((4 : ℝ) • A - 1) = (-7 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, h2]
    module
  have hd := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at hd
  nlinarith [mul_self_nonneg (Matrix.det ((4 : ℝ) • A - 1))]
