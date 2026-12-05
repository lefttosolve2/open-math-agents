import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2

theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2.H3 := by
  unfold OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2.H3
  rintro ⟨n₀, h₀⟩ hstep hfin
  have hne : hfin.toFinset.Nonempty := ⟨n₀, (Set.Finite.mem_toFinset hfin).mpr h₀⟩
  have hM := (Set.Finite.mem_toFinset hfin).mp (hfin.toFinset.max'_mem hne)
  obtain ⟨m, hm, hlt⟩ := hstep (hfin.toFinset.max' hne) hM
  have hle : m ≤ hfin.toFinset.max' hne :=
    hfin.toFinset.le_max' m ((Set.Finite.mem_toFinset hfin).mpr hm)
  omega
