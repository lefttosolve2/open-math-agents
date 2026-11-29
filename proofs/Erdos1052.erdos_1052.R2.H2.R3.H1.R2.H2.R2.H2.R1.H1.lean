import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2.H2.R1
-- Credit: @diesimones
-- H1 := ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1.H1 := by
  intro p e
  exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)

