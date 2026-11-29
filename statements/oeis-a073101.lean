import Mathlib

/-!
# A073101: number of solutions of 4/n = 1/x + 1/y + 1/z with 0 < x < y < z

Source: https://oeis.org/A073101
Credit: @gaudinfrederic

Conjecture (Erdős and Straus, 1948, verbatim in the entry): "for any
positive integer n >= 2 the equation 4/n = 1/x + 1/y + 1/z has a
solution with positive integers x, y and z (without the additional
requirement 0 < x < y < z)."

## Encoding

* The equation is stated over `ℚ` with natural casts; the guards
  `1 ≤ x`, `1 ≤ y`, `1 ≤ z` make the denominators nonzero, so the
  rational equation is equivalent to the Diophantine one.
-/

namespace OMA.S_oeis_a073101

/-- The Erdős-Straus conjecture: for every `n ≥ 2` there are positive
integers `x, y, z` with `4/n = 1/x + 1/y + 1/z`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ,
    1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
      (4 : ℚ) / n = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  sorry

end OMA.S_oeis_a073101
