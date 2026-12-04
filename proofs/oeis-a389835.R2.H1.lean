import OMAReductions.R_oeis_a389835_R2

-- Step oeis-a389835.R2.H1: hypothesis H1 of reduction oeis-a389835.R2
-- The binary weight of fib 4366 is 1611 (kernel check), and 4366 < 1611 * e.

open OMA.S_oeis_a389835 in
theorem OMA.solution : OMA.R_oeis_a389835_R2.H1 := by
  show 4366 ∈ S
  have hw : wt (Nat.fib 4366) = 1611 := by
    unfold wt
    decide +kernel
  refine ⟨by norm_num, ?_⟩
  rw [hw]
  push_cast
  nlinarith [Real.exp_one_gt_d9]
