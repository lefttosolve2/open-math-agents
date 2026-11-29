import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R1

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R2.H2.R1.H1.R1
-- Credit: @josusanmartin
-- A base-p digit at position r that is at least p / 2 already makes m % p ^ (r + 1) at least p ^ (r + 1) / 2.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro p m r hd
  have h3 := Nat.mul_le_mul_left (p ^ r) hd
  rw [Nat.mod_pow_succ, pow_succ]
  nlinarith [h3, Nat.zero_le (m % p ^ r)]
