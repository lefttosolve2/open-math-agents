import OMAStatements.S_mo_297153
import Mathlib

/-!
Split off the term i = 0 of the sum (it is β), and rewrite each remaining
term β^(2^(i+1)) as (β^2)^(2^i) using 2^(i+1) = 2 * 2^i and pow_mul.
-/

theorem OMA.solution : type_of% @OMA.S_mo_297153.main := by
  intro β n
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [show 2 ^ (i + 1) = 2 * 2 ^ i from pow_succ' 2 i, pow_mul]
