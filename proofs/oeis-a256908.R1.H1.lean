import OMAReductions.R_oeis_a256908_R1
import Mathlib

/-! # oeis-a256908.R1.H1

Step `H1` of the reduction `OMA.R_oeis_a256908_R1` is discharged by that
reduction's auxiliary lemma `first_hypothesis`.
-/

open OMA.R_oeis_a256908_R1

theorem OMA.solution : OMA.R_oeis_a256908_R1.H1 := by
  exact first_hypothesis
