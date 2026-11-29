import Mathlib

/-!
# OEIS A364366

The row-symmetric Fibonaccian triangle is a triangle of Whitney numbers of levels of
the (3,n)-th symmetric Fibonaccian lattice. For `m = 3`, ballot-admissible counts are
conjectured to agree with OEIS A004148.
-/

namespace OMA.S_oeis_a364366

/-- The flattened triangle of Whitney numbers, in row order. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 1
  | 9 => 1
  | 10 => 3
  | 11 => 4
  | 12 => 5
  | 13 => 4
  | 14 => 3
  | 15 => 1
  | 16 => 1
  | 17 => 4
  | 18 => 7
  | 19 => 10
  | 20 => 11
  | 21 => 10
  | 22 => 7
  | 23 => 4
  | 24 => 1
  | 25 => 1
  | 26 => 5
  | 27 => 11
  | 28 => 18
  | 29 => 24
  | 30 => 26
  | 31 => 24
  | 32 => 18
  | 33 => 11
  | 34 => 5
  | 35 => 1
  | 36 => 1
  | 37 => 6
  | 38 => 16
  | 39 => 30
  | 40 => 46
  | 41 => 58
  | 42 => 63
  | 43 => 58
  | 44 => 46
  | 45 => 30
  | 46 => 16
  | 47 => 6
  | 48 => 1
  | 49 => 1
  | 50 => 7
  | 51 => 22
  | 52 => 47
  | 53 => 81
  | 54 => 116
  | 55 => 143
  | 56 => 158
  | 57 => 143
  | 58 => 116
  | 59 => 81
  | 60 => 47
  | 61 => 22
  | 62 => 7
  | 63 => 1
  | _ => 0

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a364366
