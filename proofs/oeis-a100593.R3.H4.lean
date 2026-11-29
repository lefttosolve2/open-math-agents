import OMAReductions.R_oeis_a100593_R3
import Mathlib

/-!
A finite check: for `s ≤ 16`, never are both `s` and `33 - s` semiprimes (the semiprimes up to
`16` are `4, 6, 9, 10, 14, 15`, and `29, 27, 24, 23, 19, 18` are not semiprimes). The reduction
file records this check as `h4_true`.
-/

theorem OMA.solution : OMA.R_oeis_a100593_R3.H4 :=
  OMA.R_oeis_a100593_R3.h4_true
