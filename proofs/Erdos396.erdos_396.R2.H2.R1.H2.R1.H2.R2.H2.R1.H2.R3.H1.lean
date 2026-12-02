import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3

open Finset

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3.H1 := by
  intro B M hM hbound
  have hsub : M.primeFactors ⊆ (Icc 2 B).filter Nat.Prime := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpp, hdvd, _⟩ := hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.two_le, hbound p hpp hdvd⟩, hpp⟩
  refine ⟨hsub, ?_⟩
  calc
    M.primeFactors.card ≤ ((Icc 2 B).filter Nat.Prime).card := card_le_card hsub
    _ ≤ (Icc 2 B).card := card_le_card (filter_subset _ _)
    _ = B + 1 - 2 := by rw [Nat.card_Icc]
    _ = B - 1 := by omega
