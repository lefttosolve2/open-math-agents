import OMAStatements.S_mse_2331321
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2331321.main := by
  intro n A hA
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hd
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have h1 : A.mulVec v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hAv
    exact hAv.symm
  have h2 : dotProduct v (A.mulVec v) = -dotProduct v (A.mulVec v) := by
    calc dotProduct v (A.mulVec v) = dotProduct (A.transpose.mulVec v) v := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = -dotProduct v (A.mulVec v) := by
          rw [hA, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  have h3 : dotProduct v v = 0 := by
    rw [h1] at h2
    linarith
  exact hv (dotProduct_self_eq_zero.mp h3)
