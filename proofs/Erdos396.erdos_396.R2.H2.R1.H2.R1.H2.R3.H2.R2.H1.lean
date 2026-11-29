import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R3.H2.R2.H1
-- Credit: @brandgoett2001

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R2.H1
  intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  have h0 := Nat.lt_mul_div_succ n hq
  have h1 : 2 * n / p ^ j < 2 * (n / p ^ j) + 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    nlinarith
  generalize 2 * n / p ^ j = a at h1 ⊢
  generalize n / p ^ j = b at h1 ⊢
  omega
