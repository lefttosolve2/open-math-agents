import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R3_H2_R3
import Mathlib

-- The set S ∩ [1, x] is the coercion of the filtered finset when every element of S is at least 1.
theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R3.H2 := by
  intro S hS x
  have h : ((S : Set ℕ) ∩ Set.Icc 1 x) = ((S.filter (· ≤ x) : Finset ℕ) : Set ℕ) := by
    ext a
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨ha, _, hx⟩; exact ⟨ha, hx⟩
    · rintro ⟨ha, hx⟩; exact ⟨ha, hS a ha, hx⟩
  rw [h, Set.ncard_coe_finset]
