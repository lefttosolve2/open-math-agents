import OMAReductions.R_oeis_a307812_R1
import Mathlib

/-!
The finite half: the two listed values are attained, with witnesses n = 1 and n = 5. The
reduction file records this check as `h2_true`.
-/

theorem OMA.solution : OMA.R_oeis_a307812_R1.H2 :=
  OMA.R_oeis_a307812_R1.h2_true
