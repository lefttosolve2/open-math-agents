import OMAStatements.S_mse_2110877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2110877.main := by
  intro n A hA
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
  have hskew : dotProduct v (Matrix.mulVec A v) = 0 := by
    have e1 : dotProduct v (Matrix.mulVec A v) = dotProduct (Matrix.mulVec A.transpose v) v := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [hA, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm (Matrix.mulVec A v) v] at e1
    linarith
  rw [hv, dotProduct_self_eq_zero] at hskew
  exact hv0 hskew
