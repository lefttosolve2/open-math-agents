import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R3
import Mathlib

namespace OMAE1052Cop

theorem cop : ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e) := by
  intro p e
  rw [add_comm]
  exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)

end OMAE1052Cop

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R3.H2 :=
  OMAE1052Cop.cop
