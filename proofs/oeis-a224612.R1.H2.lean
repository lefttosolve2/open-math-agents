import OMAReductions.R_oeis_a224612_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a224612_R1.H2 := by
  unfold OMA.R_oeis_a224612_R1.H2
  intro n _
  exact Nat.prime_nth_prime (n - 1)
