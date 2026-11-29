import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R2.H3.R1.H1

Modulo remainder from divisibility of `n - i` by `p`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R1.H1 := by
  rintro n p i hip hin ⟨c, hc⟩
  have hn : n = p * c + i := by omega
  rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]
