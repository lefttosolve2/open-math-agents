import OMAStatements.S_mse_1605229
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1605229.main := by
  intro n A B hA hB hA1 hAB
  have e : (A + 1) * (A + 1) = A * A + A + A + 1 := by noncomm_ring
  rw [e, hA] at hA1
  have h2 : A + A = 0 := by
    have h := sub_eq_zero.mpr hA1
    rw [← h]
    abel
  have hA0 : A = 0 := by
    have h3 : A = (2 : ℝ)⁻¹ • (A + A) := by
      rw [← two_smul ℝ A, smul_smul]
      norm_num
    rw [h3, h2, smul_zero]
  subst hA0
  simp
