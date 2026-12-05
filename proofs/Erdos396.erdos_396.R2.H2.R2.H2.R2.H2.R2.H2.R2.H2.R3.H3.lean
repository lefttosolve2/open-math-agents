import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R2.H2.R3.H3
/-! n − n % p is a multiple of p (`Nat.dvd_sub_mod`). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H3 := by
  intro n p i _ _ h
  subst h
  exact Nat.dvd_sub_mod n
