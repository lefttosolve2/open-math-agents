import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R2

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_i_R2.H3 := by
  unfold OMA.R_Erdos1072_erdos_1072_parts_i_R2.H3
  rintro ⟨p, hp⟩ h
  intro hfin
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image _ id hfin ⟨p, hp⟩
  obtain ⟨b, hb, hab⟩ := h a ha
  exact (not_le.mpr hab) (hmax b hb)
