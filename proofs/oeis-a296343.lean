import OMAStatements.S_oeis_a296343
import Mathlib

/-!
# Formal Proof of `oeis-a296343`
-/

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a296343.main := by
  try unfold OMA.S_oeis_a296343.a at *
  try simp only [OMA.S_oeis_a296343.a] at *
  intros
  try simp only [OMA.S_oeis_a296343.a] at *
  grind
