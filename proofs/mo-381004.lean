import OMAStatements.S_mo_381004
import Mathlib

-- Problem: counting weakly separated pairs (MathOverflow 381004), case k = 3, n = 6
-- Direct finite computation: 14 admissible 3-subsets of {1,...,6}, 108 ordered weakly separated
-- pairs, i.e. N = 54 unordered pairs.

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_381004.main := by
  decide +kernel
