import OMAReductions.R_oeis_a116943_R1
import Mathlib

/-!
# Proof of `oeis-a116943.R1.H1`

`H1` is the range `n <= 48` of A116943: for `n >= 9`, the base-5 expansion of `2 ^ n`
contains a digit 4, or a digit 3 that is not the final one, so `a n`, which counts those digits, is
positive. For a fixed `n` the expansion is a finite list computed by division, `count` and `tail`
are structural, and the whole statement is a numeral computation, so `interval_cases` plus one
kernel evaluation per case closes the range.
-/

theorem OMA.solution : OMA.R_oeis_a116943_R1.H1 := by
  intro n hn hge
  interval_cases n
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
