import OMAReductions.R_Erdos340_erdos_340_variants_cofinite_sub_R1

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1.H1 := by
  rintro ⟨N₀, hN⟩
  rw [Filter.eventually_cofinite]
  apply (Set.finite_lt_nat N₀).subset
  intro n hn
  show n < N₀
  by_contra hge
  have hge' : n ≥ N₀ := by omega
  obtain ⟨i, d, _, heq⟩ := hN n hge'
  apply hn
  have hn' : n = Finset.greedySidon (i + d) - Finset.greedySidon i := by omega
  rw [hn']
  exact Set.sub_mem_sub (Set.mem_range_self _) (Set.mem_range_self _)
