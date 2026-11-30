import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3
import Mathlib

open Set

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3.H2 := by
  intro S hS x
  have h : (↑(S.filter (· ≤ x)) : Set ℕ) = (S : Set ℕ) ∩ Icc 1 x := by
    ext a
    simp only [Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_Icc]
    exact ⟨fun ha => ⟨ha.1, hS a ha.1, ha.2⟩, fun ha => ⟨ha.1, ha.2.2⟩⟩
  rw [← h, ncard_coe_finset]
