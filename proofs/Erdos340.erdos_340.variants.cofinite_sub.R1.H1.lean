import OMAReductions.R_Erdos340_erdos_340_variants_cofinite_sub_R1

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1.H1 := by
  unfold OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1.H1
  rintro ⟨N₀, h⟩
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨i, d, -, hid⟩ := h n hn
  have e : n = Finset.greedySidon (i + d) - Finset.greedySidon i := by omega
  rw [e]
  exact Set.sub_mem_sub (Set.mem_range_self _) (Set.mem_range_self _)
