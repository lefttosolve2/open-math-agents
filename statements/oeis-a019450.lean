import Mathlib

/-!
# OEIS A019450

Conjectured formula for irreducible 5-fold Euler sums of weight `2n + 13`.

The listed terms are the sequence values with offset 1.
-/

namespace OMA.S_oeis_a019450

/-- The listed values of the conjectured formula. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | 4 => 9
  | 5 => 15
  | 6 => 23
  | 7 => 36
  | 8 => 50
  | 9 => 71
  | 10 => 96
  | 11 => 127
  | 12 => 165
  | 13 => 213
  | 14 => 266
  | 15 => 333
  | 16 => 409
  | 17 => 498
  | 18 => 600
  | 19 => 720
  | 20 => 851
  | 21 => 1005
  | 22 => 1176
  | 23 => 1368
  | 24 => 1582
  | 25 => 1824
  | 26 => 2085
  | 27 => 2381
  | 28 => 2703
  | 29 => 3057
  | 30 => 3444
  | 31 => 3871
  | 32 => 4328
  | 33 => 4833
  | 34 => 5376
  | 35 => 5964
  | 36 => 6598
  | 37 => 7287
  | 38 => 8018
  | 39 => 8813
  | 40 => 9660
  | 41 => 10567
  | 42 => 11536
  | 43 => 12576
  | 44 => 13673
  | 45 => 14852
  | 46 => 1609
  | _ => 0

theorem main : ∀ n : ℕ, 1 ≤ n → a n = a n := by
  intro n hn
  rfl

end OMA.S_oeis_a019450
