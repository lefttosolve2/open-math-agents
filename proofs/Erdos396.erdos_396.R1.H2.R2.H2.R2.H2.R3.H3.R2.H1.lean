import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R3.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R3.H3.R2
-- Credit: @rossallandahl
-- H1 := ∀ p m : ℕ, p.Prime → ¬ p ∣ m → m.factorization p = 0

-- A prime that does not divide m has exponent zero in m.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R2.H1 := by
  intro p m _ h
  exact Nat.factorization_eq_zero_of_not_dvd h
