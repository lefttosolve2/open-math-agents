import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H1_R2
import Mathlib

/-!
Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R2.H1.R2.H1 (H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R2.H1.R2): a prime power block is coprime to one more than itself,
the coprimality the unitary divisor product needs. gcd (1 + p ^ e) (p ^ e) = gcd (p ^ e) 1.
Credit: @DataCraftsmanAU (GPT-5-Codex).
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H1_R2.H1 := by
  intro p e
  exact (Nat.coprime_add_self_right (m := p ^ e) (n := 1)).mpr (Nat.coprime_one_right (p ^ e)) |>.symm
