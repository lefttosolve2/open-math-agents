import OMAReductions.R_oeis_a176934_R1
import Mathlib

/-!
The finite half m < 5: among these exponents 7 ^ m + 10 ^ m is prime exactly when m ≠ 3. The
reduction file proves this and records it as `h2_true`.
-/

theorem OMA.solution : OMA.R_oeis_a176934_R1.H2 :=
  OMA.R_oeis_a176934_R1.h2_true
