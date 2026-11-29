import OMAReductions.R_oeis_a088060_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a088060_R1.H2 := by
  unfold OMA.R_oeis_a088060_R1.H2
  intro m k h
  by_contra hc
  have := Nat.fib_mono (not_lt.1 hc)
  omega
