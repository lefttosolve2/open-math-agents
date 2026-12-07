import OMAReductions.R_Green91_green_91_R1

-- Step Green91.green_91.R1.H2: hypothesis H2 of reduction Green91.green_91.R1
-- Credit: @caa1982

theorem OMA.solution : OMA.R_Green91_green_91_R1.H2 := by
  intro f hf
  filter_upwards [hf.bound (by norm_num : (0 : ℝ) < 1 / 100)] with n hn
  simp only [Real.norm_eq_abs, Nat.abs_cast] at hn
  linarith [le_abs_self (f n)]
