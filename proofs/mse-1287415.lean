import OMAStatements.S_mse_1287415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1287415.main := by
  intro n M h
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hT : Matrix.mulVec M.transpose v = v := by
    have h' := congrArg (fun A => Matrix.mulVec A v) h
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, zero_add,
      Matrix.one_mulVec] at h'
    exact h'
  have hvv : dotProduct v v = 0 := by
    calc dotProduct v v = dotProduct v (Matrix.mulVec M.transpose v) := by rw [hT]
      _ = dotProduct (Matrix.vecMul v M.transpose) v := Matrix.dotProduct_mulVec _ _ _
      _ = 0 := by rw [Matrix.vecMul_transpose, hv, zero_dotProduct]
  exact hv0 (dotProduct_self_eq_zero.mp hvv)
