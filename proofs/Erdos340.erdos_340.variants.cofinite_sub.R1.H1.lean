import OMAReductions.R_Erdos340_erdos_340_variants_cofinite_sub_R1

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1.H1 := by
  intro h
  obtain ⟨N₀, hN⟩ := h
  rw [Filter.eventually_cofinite]
  refine (Set.finite_lt_nat N₀).subset ?_
  intro n hn
  simp only [Set.mem_setOf_eq] at hn
  by_contra hlt
  have hge : N₀ ≤ n := Nat.le_of_not_lt hlt
  obtain ⟨i, d, _, hd⟩ := hN n hge
  apply hn
  refine ⟨Finset.greedySidon (i + d), ⟨i + d, rfl⟩, Finset.greedySidon i, ⟨i, rfl⟩, ?_⟩
  dsimp only
  omega
