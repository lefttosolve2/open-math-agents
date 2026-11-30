import Mathlib

/-!
# OEIS A145027

The entry conjectures that, assuming the A000382 recurrence, `a(n)` equals
`A000382(n + 2) - A000382(n + 1)` for `n ≥ 4`.
-/

namespace OMA.S_oeis_a145027

def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | n + 4 => a (n + 3) + a (n + 2) + a (n + 1)

theorem main :
    ∀ n : ℕ, 4 ≤ n →
      a n = a (n - 1) + a (n - 2) + a (n - 3) := by
  sorry

end OMA.S_oeis_a145027
