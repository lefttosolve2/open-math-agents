import OMAReductions.R_oeis_a343564_R1
import Mathlib

/-!
The sum defining the sequence ranges over a finite filtered set, so for each n up to 120 both
sides of the equivalence are decided by kernel evaluation.
-/

theorem OMA.solution : OMA.R_oeis_a343564_R1.H1 := by
  unfold OMA.R_oeis_a343564_R1.H1
  decide +kernel
