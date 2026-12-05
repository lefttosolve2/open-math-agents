import OMAReductions.R_oeis_a003327_R2

-- Step oeis-a003327.R2.H1: hypothesis H1 of reduction oeis-a003327.R2
-- Credit: @xiehaifeng717-ui
-- H1 := ∀ n : ℕ, 7373170279850 < n → n ≤ 7373170279914 → IsSumOfFourPositiveCubes n

theorem OMA.solution : OMA.R_oeis_a003327_R2.H1 :=
  OMA.R_oeis_a003327_R2.finite_window

