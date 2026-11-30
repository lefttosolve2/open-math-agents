import OMAReductions.R_oeis_a185455_R1
import Mathlib

/-!
A single witness serves the whole range: iterate number 160 of the trajectory of 7 already exceeds
1000000000000, as kernel evaluation confirms.
-/

open OMA.S_oeis_a185455 in
theorem A185455Witness : 1000000000000 < f^[160] 7 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a185455_R1.H1 :=
  fun _ hM => ⟨160, lt_of_le_of_lt hM A185455Witness⟩
