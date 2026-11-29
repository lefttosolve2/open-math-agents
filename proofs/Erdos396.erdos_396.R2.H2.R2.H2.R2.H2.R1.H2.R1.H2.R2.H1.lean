import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H1
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2.H1 := by
  intro n p i hip hin hd
  have hn : n = i + (n - i) := by omega
  rw [hn, show i + (n - i) = i + ((n - i) / p) * p from by rw [Nat.div_mul_cancel hd]]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hip]
