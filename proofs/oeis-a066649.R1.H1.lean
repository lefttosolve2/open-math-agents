import OMAReductions.R_oeis_a066649_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a066649_R1.H1 := by
  constructor
  · intro x y hxy
    dsimp only at hxy
    nlinarith
  · intro a _ha
    ring
