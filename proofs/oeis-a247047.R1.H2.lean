import OMAReductions.R_oeis_a247047_R1
import Mathlib

/-!
The finite half: 6, 8 and 15 qualify (their squares, cubes and fourth powers have 2, 3 and 4
distinct decimal digits). The reduction file records this evaluation as `h2_true`.
-/

theorem OMA.solution : OMA.R_oeis_a247047_R1.H2 :=
  OMA.R_oeis_a247047_R1.h2_true
