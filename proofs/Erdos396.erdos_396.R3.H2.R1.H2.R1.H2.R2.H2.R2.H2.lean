-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R2.H2
-- Credit: @filandra (clone of merged proof of Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R2.H2.R2.H2)

import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2

/- Updated for the merged statement of H2: p^j ≤ 2(n mod p^j) ≤ 2n. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro n p j _ _ h
  exact h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
