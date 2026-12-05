import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H2.R2.H3
/-! |B \ A| = |B| − |A| when A ⊆ B, so |B| ≤ 2(|B| − |A|) gives |A| ≤ |B|/2. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2.H3 := by
  intro A B h hc
  rw [Finset.card_sdiff_of_subset h] at hc
  have := Finset.card_le_card h
  omega
