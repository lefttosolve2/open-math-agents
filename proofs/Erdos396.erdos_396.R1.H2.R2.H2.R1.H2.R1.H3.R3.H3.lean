import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1.H3.R3.H3
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R3.H3 := by
  intro n p j hp _ h
  exact Nat.le_log_of_pow_le hp.one_lt (le_trans h (by have := Nat.mod_le n (p ^ j); omega))
