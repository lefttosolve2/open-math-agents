import OMAStatements.S_oeis_a259934
import Mathlib

/-!
# Proof of `oeis-a259934`
-/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_oeis_a259934.main := by
  try unfold OMA.S_oeis_a259934.d
  intros
  try simp only [OMA.S_oeis_a259934.d] at *
  grind
