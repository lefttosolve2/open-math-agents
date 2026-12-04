import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3

open Set

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3.H2 := by
  intro S hS x
  have heq : ((S.filter (· ≤ x) : Finset ℕ) : Set ℕ) = (S : Set ℕ) ∩ Icc 1 x := by
    ext a
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Set.mem_inter_iff, Finset.mem_coe, Set.mem_Icc]
    constructor
    · rintro ⟨ha, hax⟩
      exact ⟨ha, hS a ha, hax⟩
    · rintro ⟨ha, _, hax⟩
      exact ⟨ha, hax⟩
  rw [← heq, Set.ncard_coe_finset]
