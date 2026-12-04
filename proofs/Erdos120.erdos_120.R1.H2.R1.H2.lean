import OMAReductions.R_Erdos120_erdos_120_R1_H2_R1
-- Step Erdos120.erdos_120.R1.H2.R1.H2: hypothesis H2 of reduction Erdos120.erdos_120.R1.H2.R1
-- Credit: @ehsanmok
-- If B ⊆ A then every affine image of B lies in the matching image of A, so the witness set E for B
-- also works for A.

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R1_H2_R1.H2 := by
  intro A B hBA hB
  obtain ⟨E, hm, hv, h⟩ := hB
  exact ⟨E, hm, hv, fun a b ha hA => h a b ha ((Set.image_mono hBA).trans hA)⟩
