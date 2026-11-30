import OMAReductions.R_oeis_a006881_R3
import Mathlib

/-!
The finite window 83 ≤ n ≤ 8192. The reduction file records this check as `finite_part`.
-/

theorem OMA.solution : OMA.R_oeis_a006881_R3.H1 :=
  OMA.R_oeis_a006881_R3.finite_part
