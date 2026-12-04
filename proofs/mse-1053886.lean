import OMAStatements.S_mse_1053886
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1053886.main := by
  intro A hA
  have CH : A ^ 2 = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  have hdet : A.det = 0 := by
    have h : A.det ^ 3 = 0 := by
      rw [← Matrix.det_pow, hA]
      simp
    exact pow_eq_zero_iff (by norm_num) |>.mp h
  rw [hdet, zero_smul, sub_zero] at CH
  have h3 : A ^ 3 = (A.trace * A.trace) • A := by
    rw [pow_succ, CH, smul_mul_assoc, ← sq, CH, smul_smul]
  rw [h3] at hA
  rw [CH]
  rcases smul_eq_zero.mp hA with h | h
  · have ht : A.trace = 0 := mul_self_eq_zero.mp h
    rw [ht, zero_smul]
  · rw [h, smul_zero]
