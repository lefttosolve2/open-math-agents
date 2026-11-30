import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R1.H2 := by
  intro A _ _
  rw [rank_eq_zero_iff]
  intro x
  refine ⟨(addOrderOf x : ℤ), ?_, ?_⟩
  · exact_mod_cast (isOfFinAddOrder_of_finite x).addOrderOf_pos.ne'
  · rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]
