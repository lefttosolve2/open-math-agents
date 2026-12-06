import OMAReductions.R_oeis_a362450_R1

-- Step oeis-a362450.R1.H1: hypothesis H1 of reduction oeis-a362450.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, n ≤ 8 → T n 0 ≤ 1

theorem OMA.solution : OMA.R_oeis_a362450_R1.H1 := by
  intro n hn
  interval_cases n <;> decide

