import OMAReductions.R_oeis_a176934_R2
import Mathlib

/-!
Write `m = 2 ^ k * d` with `d` odd. If `d > 1`, then `7 ^ 2 ^ k + 10 ^ 2 ^ k` is a proper divisor
of `7 ^ m + 10 ^ m` (sum of two odd powers), so the latter is not prime. The reduction file
records this argument as `h1_true`.
-/

theorem OMA.solution : OMA.R_oeis_a176934_R2.H1 :=
  OMA.R_oeis_a176934_R2.h1_true
