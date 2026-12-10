-- oeis-a159715.R1: direct computation from a(n) = 2n 3^(n-2) for n >= 2.
import OMAReductions.R_oeis_a159715_R1
import Mathlib

open OMA.S_oeis_a159715

theorem OMA.solution : OMA.R_oeis_a159715_R1.H2 := by
  intro n hn
  unfold a
  rw [if_neg (by omega)]
  ring
