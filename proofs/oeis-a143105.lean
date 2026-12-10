import OMAStatements.S_oeis_a143105
import Mathlib

/-!
# Formal Proof of `oeis-a143105`
-/

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143105.main := by
  try unfold OMA.S_oeis_a143105.a at *
  try simp only [OMA.S_oeis_a143105.a] at *
  first | rfl | decide +kernel | norm_num
