import OMAReductions.R_mo_415812_R1
import Mathlib

/-! # mo-415812.R1.H1

The hypothesis `H1` of the reduction `OMA.R_mo_415812_R1` is discharged by the
reduction's own auxiliary lemma `primitive_step`, so the step closes immediately.
-/

open OMA.R_mo_415812_R1

theorem OMA.solution : OMA.R_mo_415812_R1.H1 := by
  exact primitive_step
