import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R3.H3.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R3.H3.R3
-- Credit: @Stewasev
-- H3 := ∀ p m : ℕ, p.Prime → ¬ p ∣ m → padicValNat p m = 0

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R3.H3 := by
  intro p m _ h
  exact padicValNat.eq_zero_of_not_dvd h

