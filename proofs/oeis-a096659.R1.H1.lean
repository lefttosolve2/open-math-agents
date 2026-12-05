import OMAReductions.R_oeis_a096659_R1

-- Step oeis-a096659.R1.H1
-- Credit: @markgoho
-- Witness: the shifted Euler polynomial, C = (n - 1)^2 + (n - 1) + 41.

theorem OMA.solution : OMA.R_oeis_a096659_R1.H1 := by
  intro n h1 h2
  refine ⟨(n - 1) ^ 2 + (n - 1) + 41, ?_⟩
  intro x hx
  interval_cases n <;> interval_cases x <;> norm_num
