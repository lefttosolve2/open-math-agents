import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2
-- Credit: @Oceanswave

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2.H1 := by
  intro n p i hip hin hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hn : n = p * q + i := by omega
  rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]
