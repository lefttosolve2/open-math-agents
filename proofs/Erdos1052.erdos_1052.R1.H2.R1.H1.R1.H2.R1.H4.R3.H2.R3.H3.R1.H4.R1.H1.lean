import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R1
import Mathlib

/-!
# Step H1 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H4.R1`

For `n > 0`: `2 ^ padicValNat 2 n` divides `n` (Mathlib `pow_padicValNat_dvd`) and
`padicValNat 2 n = n.factorization 2` (Mathlib `Nat.factorization_def`).
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R1.H1 := by
  intro n h
  exact ⟨pow_padicValNat_dvd, Eq.symm (Nat.factorization_def n (by norm_num))⟩
