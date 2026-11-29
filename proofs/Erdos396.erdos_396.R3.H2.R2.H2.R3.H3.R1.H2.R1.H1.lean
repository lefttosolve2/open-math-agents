import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R1.H1
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R1.H1 := by
  intro n k p i hkn hik hnp
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  have h1 : 0 < n - i := by omega
  have := Nat.le_of_dvd h1 hd
  omega

