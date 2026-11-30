import OMAReductions.R_oeis_a254130_R1

-- Step oeis-a254130.R1.H1: hypothesis H1 of reduction oeis-a254130.R1
-- Credit: @DataCraftsmanAU
-- The digits of 16 are 1 and 6, and 16! = 20922789888000 has neither.

open OMA.S_oeis_a254130

theorem OMA.solution : OMA.R_oeis_a254130_R1.H1 := by
  show ExclusionaryFactorial 16
  intro d hd
  rw [show Nat.factorial 16 = 20922789888000 by decide +kernel]
  norm_num at hd ⊢
  all_goals omega
