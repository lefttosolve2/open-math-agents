import Mathlib

/-!
# OEIS A179791

A179791 lists the values `x` at which the minimum positive distance `d` between
`x^9` and a square `y^2` (with `x` not a square) reaches a new record low.
A179790 lists the corresponding distances.

Conjecture (Artur Jasinski): for any positive `x ≥ A179791(n)`, the distance between
`x^9` and the square of any `y` (such that `x ≠ k^2` and `y ≠ k^9`) cannot be less
than `A179790(n)`.

Source: https://oeis.org/A179791

-- Credit: @max-otc
-/

namespace OMA.S_oeis_a179791

/-- Minimal distance from `x^9` to a perfect square. -/
def dist9 (x : ℕ) : ℕ :=
  min (x ^ 9 - (Nat.sqrt (x ^ 9)) ^ 2) ((Nat.sqrt (x ^ 9) + 1) ^ 2 - x ^ 9)

/-- `x` is a positive non-square. -/
def nonSq (x : ℕ) : Bool :=
  decide (0 < x) && decide (Nat.sqrt x * Nat.sqrt x ≠ x)

/-- `x` is a record position: a non-square whose minimal distance is strictly
smaller than that of every smaller positive non-square. -/
def isRec (x : ℕ) : Bool :=
  nonSq x && (List.range x).all (fun x' => !nonSq x' || decide (dist9 x < dist9 x'))

/-- A179791(n), offset 1. -/
noncomputable def a179791 (n : ℕ) : ℕ :=
  Nat.nth (fun x => isRec x = true) (n - 1)

/-- A179790(n), offset 1. -/
noncomputable def a179790 (n : ℕ) : ℕ :=
  dist9 (a179791 n)

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∀ x : ℕ, 0 < x → a179791 n ≤ x →
      ∀ y : ℕ, 0 < y →
        (¬ ∃ k : ℕ, x = k ^ 2) →
        (¬ ∃ k : ℕ, y = k ^ 9) →
          a179790 n ≤ Int.natAbs ((x : ℤ) ^ 9 - (y : ℤ) ^ 2) := by
  sorry

end OMA.S_oeis_a179791
