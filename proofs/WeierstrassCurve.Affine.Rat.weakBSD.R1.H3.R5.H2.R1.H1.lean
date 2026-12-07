import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H2_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1
-- Credit: @yidakra

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H2_R1.H1 := by
  rintro A B S _ _ _ ι π hι hπ h2 ⟨G, hG⟩
  have : AddGroup.FG S := ⟨G, hG⟩
  have : Finite S := AddCommGroup.finite_of_fg_isAddTorsion S fun x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, two_pos, h2 x⟩
  exact ⟨Finite.of_injective ι hι, Finite.of_surjective π hπ⟩
