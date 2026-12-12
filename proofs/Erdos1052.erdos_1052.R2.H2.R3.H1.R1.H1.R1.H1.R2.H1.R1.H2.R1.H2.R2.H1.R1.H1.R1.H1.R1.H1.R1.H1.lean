import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1: the mod-5 sub-case split of the proved step. Vendors the merged proof of the
parent step verbatim (same divisor bound: every counted q divides the fixed Fermat number
2^(2^28)+1, so the count is at most its number of divisors). Credit: @tushargupta-hy.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro c _ _
  refine ⟨0, (2 ^ (2 ^ 28) + 1).divisors.card, ?_⟩
  intro a S _ _ _ _ _ _ _ _
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_filter] at hq
  obtain ⟨_, hdvd, m, hrest⟩ := hq
  have hv : a.factorization 2 = 28 := hrest.2.2.2.2.2.2.2.2.2.2.1
  rw [hv] at hdvd
  exact Nat.mem_divisors.mpr ⟨hdvd, Nat.add_one_ne_zero (2 ^ 2 ^ 28)⟩
