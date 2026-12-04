import OMAReductions.R_oeis_a223088_R1
import Mathlib

/-!
A finite check: none of the terms 2 to 300 of the trajectory of 82 equals 82. Carried out by
kernel evaluation.
-/

theorem OMA.solution : OMA.R_oeis_a223088_R1.H1 := by
  unfold OMA.R_oeis_a223088_R1.H1
  decide +kernel
