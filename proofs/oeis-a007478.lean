import OMAStatements.S_oeis_a007478
import Mathlib

/-!
# Formal Proof of `oeis-a007478`
-/

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007478.main := by
  try unfold OMA.S_oeis_a007478.a at *
  try simp only [OMA.S_oeis_a007478.a] at *
  first | rfl | decide +kernel | norm_num
