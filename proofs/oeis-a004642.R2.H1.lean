import OMAReductions.R_oeis_a004642_R2

-- Step oeis-a004642.R2.H1: hypothesis H1 of reduction oeis-a004642.R2
-- The reduction file already proves this hypothesis as `finite_part`.

theorem OMA.solution : OMA.R_oeis_a004642_R2.H1 := by
  exact OMA.R_oeis_a004642_R2.finite_part
