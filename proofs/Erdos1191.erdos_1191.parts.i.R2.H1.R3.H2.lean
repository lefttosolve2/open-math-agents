import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3.H2 := by
  intro S hS x
  have h : ((S : Set ℕ) ∩ Set.Icc 1 x) = ((S.filter (· ≤ x) : Finset ℕ) : Set ℕ) := by
    ext a
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, hS a h1, h2⟩
  rw [h, Set.ncard_coe_finset]
