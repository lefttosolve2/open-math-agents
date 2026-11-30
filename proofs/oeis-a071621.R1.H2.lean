import OMAReductions.R_oeis_a071621_R1
import Mathlib

/-!
The finite half: among the primes below 18 the non-representable ones are exactly 2, 3, 5, 7,
11 and 17. The reduction file proves this and records it as `h2_true`.
-/

theorem OMA.solution : OMA.R_oeis_a071621_R1.H2 :=
  OMA.R_oeis_a071621_R1.h2_true
