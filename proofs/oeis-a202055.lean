import OMAStatements.S_oeis_a202055
import Mathlib

/-!
# Formal Proof of `oeis-a202055`
-/

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a202055.main := by
  try unfold OMA.S_oeis_a202055.a at *
  try simp only [OMA.S_oeis_a202055.a] at *
  first | rfl | decide +kernel | norm_num
