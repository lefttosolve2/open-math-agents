import OMAReductions.R_Erdos1003_erdos_1003_R2

open scoped Nat

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R2.H3 := by
  unfold OMA.R_Erdos1003_erdos_1003_R2.H3
  rintro ⟨n₀, h₀⟩ hstep hfin
  have hne : hfin.toFinset.Nonempty := ⟨n₀, (Set.Finite.mem_toFinset hfin).mpr h₀⟩
  have hM : hfin.toFinset.max' hne ∈ {n : ℕ | φ n = φ (n + 1)} :=
    (Set.Finite.mem_toFinset hfin).mp (hfin.toFinset.max'_mem hne)
  obtain ⟨m, hlt, hm⟩ := hstep (hfin.toFinset.max' hne) hM
  have hle : m ≤ hfin.toFinset.max' hne :=
    hfin.toFinset.le_max' m ((Set.Finite.mem_toFinset hfin).mpr hm)
  omega
