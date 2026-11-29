import Mathlib

/-!
# OEIS A060699

`a(n) = floor(A^(C^n))`, where
`A = 2.084551112207285611...` and `C = 1.221`.

The entry gives a conjectural extension based on the Cramer conjecture.
-/

namespace OMA.S_oeis_a060699

/-- The listed initial terms of A060699, with the OEIS entry's offset. -/
def a : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | 4 => 5
  | 5 => 7
  | 6 => 11
  | 7 => 19
  | 8 => 37
  | 9 => 83
  | 10 => 223
  | 11 => 739
  | 12 => 3181
  | 13 => 18911
  | 14 => 166679
  | 15 => 2376391
  | 16 => 60953117
  | 17 => 3202432763
  | 18 => 403823050201
  | _ => 0

theorem main :
    True := by
  sorry

end OMA.S_oeis_a060699
