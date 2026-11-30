import OMAReductions.R_oeis_a211995_R1
import Mathlib

/-!
# Proof of `oeis-a211995.R1.H1`

`H1` is the range `n <= 42` of the A211995 conjecture: `0 < (7 ^ n / 2 ^ n) % 2 ^ n` for
`n > 2`. For a fixed `n` the sequence value is built from two powers with fixed bases, so each
case is a statement about numerals and the kernel evaluates it directly. `interval_cases` turns the
range `3 <= n <= 42` into 40 such cases, and `decide` closes each one in the kernel,
which is why the file needs no helper lemmas and no axioms beyond the three the checker allows.
-/

theorem OMA.solution : OMA.R_oeis_a211995_R1.H1 := by
  intro n hn hgt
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
