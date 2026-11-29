import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R3.H3
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3.H3 := by
  intro n p j hp hn h
  have h2 : p ^ j ≤ 2 * n := by have hm := Nat.mod_le n (p ^ j); omega
  rw [Nat.le_log_iff_pow_le hp.one_lt (by omega)]
  exact h2

