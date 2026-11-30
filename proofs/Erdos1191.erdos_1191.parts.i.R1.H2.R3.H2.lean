import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3
-- Step Erdos1191.erdos_1191.parts.i.R1.H2.R3.H2: hypothesis H2 of reduction Erdos1191.erdos_1191.parts.i.R1.H2.R3
-- Credit: @ehsanmok
-- The coercion of S.filter p is the set S ∩ {a | p a}, and ncard of a coerced Finset is its card.

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3.H2 := by
  intro S p _
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  rfl
