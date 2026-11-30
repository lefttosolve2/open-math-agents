import OMAReductions.R_oeis_a116020_R1
import Mathlib

/-!
The finite half: the three listed values 123, 17243 and 1772443 qualify. The reduction file
proves this by direct evaluation and records it as `h2_true`.
-/

theorem OMA.solution : OMA.R_oeis_a116020_R1.H2 :=
  OMA.R_oeis_a116020_R1.h2_true
