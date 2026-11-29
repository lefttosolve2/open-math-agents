import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3.H1 := by
  intro B M hM hsm
  have hsub : M.primeFactors ⊆ (Finset.Icc 2 B).filter Nat.Prime := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, hsm p hpp hpd⟩, hpp⟩
  refine ⟨hsub, ?_⟩
  calc M.primeFactors.card
      ≤ ((Finset.Icc 2 B).filter Nat.Prime).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 2 B).card := Finset.card_filter_le _ _
    _ = B + 1 - 2 := Nat.card_Icc 2 B
    _ ≤ B - 1 := by omega
