import OMAReductions.R_oeis_a273003_R1

-- Step oeis-a273003.R1.H1: hypothesis H1 of reduction oeis-a273003.R1
-- Credit: @rubencampanacho

open OMA.S_oeis_a273003

theorem OMA.solution : OMA.R_oeis_a273003_R1.H1 := by
  refine ⟨16, by decide, ?_⟩
  unfold IsDescendingDigits
  decide
