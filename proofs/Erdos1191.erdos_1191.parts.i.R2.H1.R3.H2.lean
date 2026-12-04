import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3.H2 := by
  intro S hS x
  rw [← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Finset.coe_filter, Set.mem_setOf_eq, Set.mem_inter_iff, Finset.mem_coe, Set.mem_Icc]
  constructor
  · rintro ⟨ha, hx⟩
    exact ⟨ha, hS a ha, hx⟩
  · rintro ⟨ha, -, hx⟩
    exact ⟨ha, hx⟩
