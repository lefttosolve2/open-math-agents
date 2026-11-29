import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R3
-- Credit: @josusanmartin
-- T' has at least rho times a positive square many elements, so it contains a triple whose coordinates witness that S1, S2, S3 are nonempty.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R3.H3 := by
  intro ρ hρ S S1 S2 S3 hS T' hT h
  have hSr : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
  have hsq : (1 : ℝ) ≤ (S.card : ℝ) ^ 2 := one_le_pow₀ hSr
  have hpos : (0 : ℝ) < (T'.card : ℝ) := by nlinarith
  have hne : T'.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨e, he⟩ := hne
  obtain ⟨h1, h2, h3⟩ := h e he
  exact ⟨Finset.card_pos.mpr ⟨_, h1⟩, Finset.card_pos.mpr ⟨_, h2⟩, Finset.card_pos.mpr ⟨_, h3⟩⟩
