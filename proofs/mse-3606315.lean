import OMAStatements.S_mse_3606315
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3606315.main := by
  intro n U hU hH
  have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hs : (star Complex.I : ℂ) = -Complex.I := by
    rw [← starRingEnd_apply]
    exact Complex.conj_I
  have hE := hH.eq
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hs] at hE
  have hUc : U.conjTranspose = U + (2 * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [two_mul, add_smul, ← add_assoc, ← hE, neg_smul]
    abel
  have hUU : U * U + (2 * Complex.I) • U = 1 := by
    have h2 : U.conjTranspose * U = 1 := h1
    rw [hUc, add_mul, Matrix.smul_mul, one_mul] at h2
    exact h2
  have e : U * U = 1 - (2 * Complex.I) • U := eq_sub_of_add_eq hUU
  have hHH : (U + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * (U + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
    simp only [add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, smul_smul,
      Complex.I_mul_I, e, two_mul, add_smul, neg_smul, one_smul]
    abel
  have h0 : U + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    open scoped ComplexOrder in exact Matrix.conjTranspose_mul_self_eq_zero.mp (by rw [hH.eq]; exact hHH)
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h0
