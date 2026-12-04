import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R3_H2_R3
-- Step Erdos1191.erdos_1191.parts.i.R3.H2.R3.H2: hypothesis H2 of reduction Erdos1191.erdos_1191.parts.i.R3.H2.R3
-- Credit: @ehsanmok
-- Every element of S is at least 1, so S ∩ Icc 1 x is the coercion of S.filter (· ≤ x), and ncard of a
-- coerced Finset is its card.

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R3.H2 := by
  intro S hS x
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  congr 1
  ext a
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Finset.mem_coe, Set.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hS a h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
