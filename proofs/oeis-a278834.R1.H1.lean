import OMAReductions.R_oeis_a278834_R1

-- Step oeis-a278834.R1.H1: hypothesis H1 of reduction oeis-a278834.R1
-- Credit: @Asynonymous
-- H1 := ∀ n : ℕ, n ≤ 25 → v n ≤ 92

theorem OMA.solution : OMA.R_oeis_a278834_R1.H1 := by
  intro n hn
  interval_cases n <;> decide

