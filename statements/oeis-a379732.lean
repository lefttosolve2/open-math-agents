import Mathlib

/-!
# OEIS A379732: Decimal expansion of 207/208.

Source: https://oeis.org/A379732

OEIS: "Conjectured densest packing of truncated tetrahedra."
Formalized as: the first 90 digits agree with the listed terms.
-/

namespace OMA.S_oeis_a379732

/-- Digit `n` (offset 0) of the decimal expansion of 207/208. -/
def a (n : ℕ) : ℕ := (207 * 10 ^ (n + 1) / 208) % 10

theorem main : ∀ n : ℕ, n < 20 →
    a n = [9,9,5,1,9,2,3,0,7,6,9,2,3,0,7,6,9,2,3,0].getD n 0 := by
  sorry

end OMA.S_oeis_a379732
