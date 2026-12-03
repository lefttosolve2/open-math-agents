import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R3
-- Adapted for Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H4.R3.H1 from the merged proof proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H1.R3.H1.lean (same hypothesis, Apache-2.0); credits below are kept.

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H1.R3
-- Credit: @ProprietorIvan
-- H1 := ∀ n : ℕ, 0 < n → 2 ^ padicValNat 2 n ∣ n ∧ 2 ^ padicValNat 2 n ≤ n

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R3.H1 := by
  intro n hn
  exact ⟨pow_padicValNat_dvd, Nat.le_of_dvd hn pow_padicValNat_dvd⟩

