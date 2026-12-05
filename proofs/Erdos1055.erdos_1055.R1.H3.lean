import OMAReductions.R_Erdos1055_erdos_1055_R1

theorem OMA.solution : OMA.R_Erdos1055_erdos_1055_R1.H3 := by
  intro h1 h2 r hfin
  obtain ⟨p, hp⟩ := h1 r
  have hne : hfin.toFinset.Nonempty := ⟨p, hfin.mem_toFinset.mpr hp⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image hfin.toFinset id hne
  obtain ⟨q, hmq, hq⟩ := h2 r m (hfin.mem_toFinset.mp hm)
  have hqm : id q ≤ id m := hmax q (hfin.mem_toFinset.mpr hq)
  exact absurd hqm (not_le.mpr hmq)
