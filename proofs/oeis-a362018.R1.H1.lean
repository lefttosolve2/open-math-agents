import OMAReductions.R_oeis_a362018_R1

-- Step oeis-a362018.R1.H1: hypothesis H1 of reduction oeis-a362018.R1
-- The digits of 327^2 = 106929 do not occur as a subsequence of the digits of 2^327.

open OMA.S_oeis_a362018 in
theorem OMA.solution : OMA.R_oeis_a362018_R1.H1 := by
  show ¬ (Nat.digits 10 (327 ^ 2)).Sublist (Nat.digits 10 (2 ^ 327))
  norm_num
  decide
