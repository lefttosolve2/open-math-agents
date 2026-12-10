import OMAStatements.S_oeis_a175425
import Mathlib

/-!
# Proof of `oeis-a175425` via `N15_lean4331_grind_smt`
-/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_oeis_a175425.main := by
  try unfold OMA.S_oeis_a175425.a
  intros
  try simp only [OMA.S_oeis_a175425.a] at *
  grind
