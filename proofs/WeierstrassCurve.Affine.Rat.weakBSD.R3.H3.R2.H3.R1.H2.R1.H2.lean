import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H2_R1
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H3.R1.H2.R1.H2
-- Credit: @faddat

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H2_R1.H2 := by
  unfold OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H2_R1.H2
  intro A _ P hfin
  have hq : Module.rank ℤ (A ⧸ Submodule.span ℤ ({P} : Set A)) = 0 := by
    rw [rank_eq_zero_iff]
    intro x
    refine ⟨(addOrderOf x : ℤ), ?_, ?_⟩
    · exact_mod_cast (isOfFinAddOrder_of_finite x).addOrderOf_pos.ne'
    · rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]
  have hs : Module.rank ℤ (Submodule.span ℤ ({P} : Set A)) ≤ 1 := by
    have := rank_span_le (R := ℤ) ({P} : Set A)
    rwa [Cardinal.mk_singleton] at this
  rw [← rank_quotient_add_rank_of_isDomain (Submodule.span ℤ ({P} : Set A)), hq, zero_add]
  exact hs
