import OMAReductions.R_Erdos830_erdos_830_parts_i_R2

theorem OMA.solution : OMA.R_Erdos830_erdos_830_parts_i_R2.H3 := by
  rintro ⟨p0, hp0⟩ hstep
  by_contra hinf
  have hfin := Set.not_infinite.mp hinf
  obtain ⟨m, hm, hmax⟩ :=
    Set.exists_max_image _ (fun p : ℕ × ℕ => p.1 + p.2) hfin ⟨p0, hp0⟩
  obtain ⟨p', hp', hlt⟩ := hstep m hm
  have h2 : p'.1 + p'.2 ≤ m.1 + m.2 := hmax p' hp'
  omega
