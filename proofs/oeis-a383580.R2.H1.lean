import OMAReductions.R_oeis_a383580_R2
import Mathlib

/-! # oeis-a383580.R2.H1

Step `H1` of the reduction `OMA.R_oeis_a383580_R2` is discharged by that
reduction's auxiliary lemma `lower_half_proved`.
-/

open OMA.R_oeis_a383580_R2

theorem OMA.solution : OMA.R_oeis_a383580_R2.H1 := by
  exact lower_half_proved
