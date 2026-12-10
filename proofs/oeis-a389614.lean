import OMAStatements.S_oeis_a389614
import Mathlib

/-!
# Formal Proof of `oeis-a389614`
-/

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a389614.main := by
  try unfold OMA.S_oeis_a389614.a at *
  try simp only [OMA.S_oeis_a389614.a] at *
  first | rfl | decide +kernel | norm_num
