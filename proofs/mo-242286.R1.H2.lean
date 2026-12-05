import OMAReductions.R_mo_242286_R1

-- Step mo-242286.R1.H2: hypothesis H2 of reduction mo-242286.R1
-- Credit: @markgoho
-- H2 := Transcendental ℚ (∑' p : {n : ℕ // n.Prime}, 1 / ((p.val : ℝ) ^ 2)) →     Irrational (∑' p : {n : ℕ // n.Prime}, 1 / ((p.val : ℝ) ^ 2))

theorem OMA.solution : OMA.R_mo_242286_R1.H2 := by
  exact OMA.R_mo_242286_R1.transfer_is_proved
