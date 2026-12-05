import OMAReductions.R_oeis_a282410_R1_H1_R1
import Mathlib

-- Step oeis-a282410.R1.H1.R1.H1: the two primes 2 and 3 are checked directly: C(3,1) = 3 and C(5,2) = 10.

theorem OMA.solution : OMA.R_oeis_a282410_R1_H1_R1.H1 := by
  intro p _ h
  rcases h with rfl | rfl <;> decide
