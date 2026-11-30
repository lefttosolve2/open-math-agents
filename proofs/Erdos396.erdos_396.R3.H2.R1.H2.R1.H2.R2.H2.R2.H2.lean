import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2
-- Adapted for Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R2.H2 from the merged proof proofs/Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1.H3.R2.H2.lean (same hypothesis, Apache-2.0); credits below are kept.

/- Updated for the merged statement of H2: p^j ≤ 2(n mod p^j) ≤ 2n. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro n p j _ _ h
  exact h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
