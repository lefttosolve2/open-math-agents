import OMAStatements.S_oeis_a194441
import Mathlib

/-!
# Formal Proof of `oeis-a194441`
-/

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a194441.main := by
  try unfold OMA.S_oeis_a194441.a at *
  try simp only [OMA.S_oeis_a194441.a] at *
  intros
  try simp only [OMA.S_oeis_a194441.a] at *
  grind
