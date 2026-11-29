import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R1.H2.R2.H1
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R2.H1 := by
  intro p n hp ⟨r, hr⟩
  refine ⟨r + 1, by omega, ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  have := Nat.zero_le (n % p ^ r)
  nlinarith [pow_pos hp.pos r]
