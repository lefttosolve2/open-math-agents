import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R2.H1.R1.H1`: `1 + p ^ e` and `p ^ e` are coprime for all `p, e : ℕ`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R1.H1 := by
  intro p e
  rw [add_comm]
  exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (p ^ e))).symm
