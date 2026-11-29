import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n p i hip hin hdvd
  rcases hdvd with ⟨k, hk⟩
  have hne : n = p * k + i := by omega
  rw [hne, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]
