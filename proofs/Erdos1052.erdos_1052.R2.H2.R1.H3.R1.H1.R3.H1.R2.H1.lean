import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R3.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R3.H1.R2
-- Credit: @jaredwilder
-- H1 := ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H1_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H1_R2.H1
  intro p e
  exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
