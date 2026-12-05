import OMAReductions.R_oeis_a035485_R1

-- Step oeis-a035485.R1.H1: hypothesis H1 of reduction oeis-a035485.R1
-- Credit: @markgoho
-- H1 := ∀ c : ℕ, 1 ≤ c → c ≤ 53 → ∃ n : ℕ, top n = c

theorem OMA.solution : OMA.R_oeis_a035485_R1.H1 := by
  exact OMA.R_oeis_a035485_R1.h1_finite
