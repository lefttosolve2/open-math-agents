import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R1.H2.R3.H3: if p ^ j is at most twice the residue of n mod p ^ j, then
-- p ^ j is at most 2 n, so j is at most the base-p logarithm of 2 n.
-- The one-line proof is copied from intellicoins1's merged proof
-- proofs/Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1.H3.R3.H3.lean (same statement, sibling reduction).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R3.H3 := by
  intro n p j hp _ h
  exact Nat.le_log_of_pow_le hp.one_lt (le_trans h (Nat.mul_le_mul_left _ (Nat.mod_le n _)))
