import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2.H1 := by
  intro n p i hip hin ⟨k, hk⟩
  have hn : n = i + p * k := by omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
