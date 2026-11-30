import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R3.H3.R1.H2.R2.H1
-- Credit: @Kaarssteun

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R2.H1 := by
  intro a L p
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih, show a + (L + 1) = (a + L) + 1 from rfl, Nat.succ_descFactorial_succ,
      Nat.factorization_mul (by omega) (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)]
    simp [add_comm]
