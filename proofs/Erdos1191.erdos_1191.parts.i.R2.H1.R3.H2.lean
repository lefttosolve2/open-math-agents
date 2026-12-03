import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3

-- Step Erdos1191.erdos_1191.parts.i.R2.H1.R3.H2: hypothesis H2 of reduction Erdos1191.erdos_1191.parts.i.R2.H1.R3
-- Credit: @ryanchard
-- H2 := ∀ (S : Finset ℕ), (∀ a ∈ S, 1 ≤ a) → ∀ x : ℕ,     (S.filter (· ≤ x)).card = ((S : Set ℕ) ∩ Icc 1 x).ncard

open Set

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3.H2 := by
  intro S hS x
  have h : ((S.filter (· ≤ x) : Finset ℕ) : Set ℕ) = (S : Set ℕ) ∩ Icc 1 x := by
    ext a
    simp only [Finset.coe_filter, mem_setOf_eq, Finset.mem_coe, mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨ha, hx⟩
      exact ⟨ha, hS a ha, hx⟩
    · rintro ⟨ha, -, hx⟩
      exact ⟨ha, hx⟩
  rw [← h, ncard_coe_finset]
