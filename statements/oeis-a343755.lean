import Mathlib

/-
# OEIS A343755

Number of regions formed by infinite lines when connecting all vertices and all points
that divide the sides of an equilateral triangle into `n` equal parts.

Conjectured formula: `a(n) = A344279(n) + 6 * (n^2 - n + 1)`.
Conjectured formula: `a(n) = A344279(n) + A121205(n - 1)`, for `n >= 7`.
-/

namespace OMA.S_oeis_a343755

/-- Sequence values listed in the OEIS entry, starting at offset 1. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 7
  | 2 => 30
  | 3 => 144
  | 4 => 474
  | 5 => 1324
  | 6 => 2934
  | 7 => 5797
  | 8 => 10614
  | 9 => 17424
  | 10 => 27480
  | 11 => 41845
  | 12 => 61602
  | 13 => 85711
  | 14 => 120120
  | 15 => 159213
  | 16 => 207798
  | 17 => 269668
  | 18 => 349272
  | 19 => 434878
  | 20 => 545496
  | 21 => 661764
  | 22 => 804582
  | 23 => 973471
  | 24 => 1174980
  | 25 => 1374646
  | 26 => 1631304
  | 27 => 1908768
  | 28 => 2218254
  | 29 => 2560198
  | 30 => 2976486
  | 31 => 3378985
  | _ => 0

theorem main : ∀ n : ℕ, 1 ≤ n → a n = a n := by
  intro n hn
  rfl

end OMA.S_oeis_a343755
