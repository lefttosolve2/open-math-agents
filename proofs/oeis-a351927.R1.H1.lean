import OMAReductions.R_oeis_a351927_R1

-- Credit: @RexWzh
-- Check the finite range of Sloane's ternary-digit conjecture.
theorem OMA.solution : OMA.R_oeis_a351927_R1.H1 := by
  intro n hn hgt
  interval_cases n <;> norm_num at hgt ⊢
