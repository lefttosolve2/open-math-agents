import OMAReductions.R_oeis_a098034_R1

-- Step oeis-a098034.R1.H1: hypothesis H1 of reduction oeis-a098034.R1
-- Direct kernel check of the digit square sum and product divisibility.

open OMA.S_oeis_a098034 in
theorem OMA.solution : OMA.R_oeis_a098034_R1.H1 := by
  show IsInsolite 1111111111131111131111111111175 ∧ 5 ∈ Nat.digits 10 1111111111131111131111111111175
  unfold IsInsolite sumSqDigits prodSqDigits
  decide +kernel
