import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R3_H2_R3

-- Step Erdos1191.erdos_1191.parts.i.R3.H2.R3.H2
-- The finite set filtered to `≤ x` is exactly `S ∩ [1, x]` when every element is at least 1.

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R3.H2 := by
  intro S hS x
  have h : ((S : Set ℕ) ∩ Set.Icc 1 x) = ↑(S.filter (· ≤ x)) := by
    ext a
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_Icc, Finset.coe_filter,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ha, -, hx⟩; exact ⟨ha, hx⟩
    · rintro ⟨ha, hx⟩; exact ⟨ha, hS a ha, hx⟩
  rw [h, Set.ncard_coe_finset]
