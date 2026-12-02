import OMAReductions.R_Erdos120_erdos_120_R1_H2_R1

-- Step Erdos120.erdos_120.R1.H2.R1.H2: hypothesis H2 of reduction Erdos120.erdos_120.R1.H2.R1
-- H2 := ∀ {A B : Set ℝ}, B ⊆ A → Erdos120For B → Erdos120For A

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R1_H2_R1.H2 := by
  intro A B h hB
  exact OMA.R_Erdos120_erdos_120_R1.good_mono h hB
