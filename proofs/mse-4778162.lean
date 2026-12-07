import OMAStatements.S_mse_4778162
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4778162.main := by
  intro n A B h v hv
  have e : (A - (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * (1 + B) = (A + A * B - (2 : ℝ) • B) - (2 : ℝ) • 1 := by
    rw [sub_mul, smul_mul_assoc, one_mul, mul_add, mul_one, smul_add]
    abel
  rw [h, zero_sub] at e
  have h1 : (A - (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * ((-(1 / 2) : ℝ) • (1 + B)) = 1 := by
    rw [mul_smul_comm, e, smul_neg, smul_smul]
    norm_num
  have h2 := mul_eq_one_comm.mp h1
  have hz : (A - (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  calc v = (((-(1 / 2) : ℝ) • (1 + B)) * (A - (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))).mulVec v := by
        rw [h2, Matrix.one_mulVec]
    _ = ((-(1 / 2) : ℝ) • (1 + B)).mulVec ((A - (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec v) := by
        rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hz, Matrix.mulVec_zero]
