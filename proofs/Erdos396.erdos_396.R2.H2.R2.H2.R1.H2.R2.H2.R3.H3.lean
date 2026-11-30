import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R3
import Mathlib
-- Adapted for Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R2.H2.R3.H3 from the merged proof proofs/Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1.H3.R3.H3.lean (same hypothesis, Apache-2.0); credits below are kept.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R3.H3 := by
  intro n p j hp _ h
  exact Nat.le_log_of_pow_le hp.one_lt (le_trans h (Nat.mul_le_mul_left _ (Nat.mod_le n _)))
