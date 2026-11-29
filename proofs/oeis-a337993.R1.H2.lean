import OMAReductions.R_oeis_a337993_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a337993_R1.H2 := by
  unfold OMA.R_oeis_a337993_R1.H2
  intro x y h
  have := Int.sub_one_lt_floor x
  linarith
