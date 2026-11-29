import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R3
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R3.H1

`p ^ e` and `p ^ e + 1` are always coprime.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R3.H1 := by
  intro p e
  rw [Nat.add_comm, Nat.coprime_self_add_left]
  exact (Nat.coprime_one_left_iff (p ^ e)).mpr trivial
