import OMAReductions.R_oeis_a224492_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a224492_R1.H2 := by
  unfold OMA.R_oeis_a224492_R1.H2
  intro m
  exact Nat.prime_nth_prime m
