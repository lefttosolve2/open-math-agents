import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro A _ P hf
  let S := Submodule.span ℤ ({P} : Set A)
  letI : Finite (A ⧸ S) := hf
  have hz : Module.rank ℤ (A ⧸ S) = 0 := by
    rw [rank_eq_zero_iff]
    intro x
    refine ⟨(addOrderOf x : ℤ), ?_, ?_⟩
    · exact_mod_cast (isOfFinAddOrder_of_finite x).addOrderOf_pos.ne'
    · rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]
  have h := rank_quotient_add_rank_of_isDomain S
  rw [hz, zero_add] at h
  rw [← h]
  simpa [S] using (rank_span_le (R := ℤ) ({P} : Set A))
