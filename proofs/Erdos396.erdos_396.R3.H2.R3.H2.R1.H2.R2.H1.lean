import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2.H1 := by
  intro n k p hkn hnp
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega
