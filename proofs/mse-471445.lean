import OMAStatements.S_mse_471445
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_471445.main := by
  intro n A h
  constructor
  · have h1 : A.det ^ 2 = (-1) ^ n := by
      rw [← Matrix.det_pow, h, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin]
    by_contra hn
    rw [Nat.not_even_iff_odd] at hn
    rw [hn.neg_one_pow] at h1
    nlinarith [sq_nonneg A.det]
  · intro l v hv hAv
    have h2 : Matrix.mulVec (A ^ 2) v = (l ^ 2) • v := by
      rw [pow_two, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, hAv, smul_smul, pow_two]
    rw [h, Matrix.neg_mulVec, Matrix.one_mulVec] at h2
    have h3 : (l ^ 2 + 1) • v = 0 := by
      rw [add_smul, one_smul, ← h2, neg_add_cancel]
    rcases smul_eq_zero.mp h3 with h4 | h4
    · nlinarith [sq_nonneg l]
    · exact hv h4
