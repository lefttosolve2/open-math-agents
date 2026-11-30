import OMAReductions.R_oeis_a223087_R1
import Mathlib

/-!
A finite check: none of the terms 2 to 300 of the trajectory of 80 equals 80. Carried out by
kernel evaluation.
-/

theorem OMA.solution : OMA.R_oeis_a223087_R1.H1 := by
  unfold OMA.R_oeis_a223087_R1.H1
  decide +kernel
