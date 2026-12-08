import Mathlib

/-!
# A213687: Numbers which are the values of the quadratic polynomial 3+4*k+7*t+8*k*t on nonnegative integers.

Source: https://oeis.org/A213687
Credit: @SirMacke

The source's comment: "In 1948 Erdos and Straus conjectured that for any positive integer n >= 2
the equation 4/n = 1/x + 1/y + 1/z has a solution with positive integers x, y and z (without the
additional requirement 0 < x < y < z)."

This is the Erdős–Straus conjecture.  As in the source, `x`, `y`, `z` are positive integers with
no ordering or distinctness requirement; the equation is read in the rational numbers.
-/

namespace OMA.S_oeis_a213687

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        (4 : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  sorry

end OMA.S_oeis_a213687
