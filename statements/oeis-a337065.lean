import Mathlib

/-!
# OEIS A337065

The sequence is formed by adding terms that have exactly one representation as
a sum of more than one consecutive prime. The conjecture is that the sum of
these terms equals the sum of all primes:
`2 + 3 + 5 + 7 + 11 + 13 + 17 + 19 + 23 + ...`.
-/

namespace OMA.S_oeis_a337065

/-- The OEIS A337065 terms, beginning at offset 1. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 5
  | 2 => 12
  | 3 => 24
  | 4 => 59
  | 5 => 97
  | 6 => 84
  | 7 => 159
  | 8 => 128
  | 9 => 144
  | 10 => 162
  | 11 => 186
  | 12 => 420
  | 13 => 647
  | 14 => 457
  | 15 => 503
  | 16 => 360
  | 17 => 1214
  | 18 => 1677
  | 19 => 532
  | 20 => 548
  | 21 => 564
  | 22 => 600
  | 23 => 624
  | 24 => 648
  | 25 => 1033
  | 26 => 1079
  | 27 => 752
  | 28 => 772
  | 29 => 798
  | 30 => 828
  | 31 => 852
  | 32 => 1315
  | 33 => 906
  | 34 => 924
  | 35 => 1924
  | 36 => 3096
  | 37 => 1667
  | 38 => 3496
  | 39 => 1208
  | 40 => 1230
  | 41 => 3834
  | 42 => 1993
  | 43 => 1360
  | 44 => 2101
  | 45 => 1446
  | 46 => 1472
  | 47 => 2251
  | _ => 1

theorem main :
    True := by
  sorry

end OMA.S_oeis_a337065
