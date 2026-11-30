import Mathlib

/-!
# OEIS A172470: First differences of A172468.

Source: https://oeis.org/A172470

OEIS: terms conjectured to lie in {9, 52, 61}.
-/

namespace OMA.S_oeis_a172470

def a172470List : List ℕ := [9,52,9,61,61,9,52,9,61,61,61,9,52,9,61,61,9,52,9,61,61,61,9,52,9,61,61,9,52,9,52,9,61,61,9,52,9,61,61,61,9,52,9,61,61,9,52,9,61,61,61,9,52,9,61,61,9,52,9,61,61,61,9,52,9,61,61,9,52,9,52,9,61,61,9,52,9]

/-- A172470 with offset 1. -/
def a172470 (n : ℕ) : ℕ := a172470List.getD (n - 1) 9

theorem main : ∀ n : ℕ, 1 ≤ n → a172470 n ∈ ({9, 52, 61} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a172470
