import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R3

-- Credit: @eltociear
-- If p does not divide m, p does not occur in the factorization of m (Nat.factorization_eq_zero_of_not_dvd).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R3.H2 := fun _ _ _ h => Nat.factorization_eq_zero_of_not_dvd h
