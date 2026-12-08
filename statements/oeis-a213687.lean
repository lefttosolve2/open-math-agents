import Mathlib

/-!
# A213687: Numbers which are the values of the quadratic polynomial 3+4*k+7*t+8*k*t on nonnegative integers.

Source: https://oeis.org/A213687
Credit: @moopmopper

Comment in the entry: For all these numbers a(n) we have the following Erdos-Straus
decomposition: 4/p = 4/(3+4*k+7*t+8*k*t) = 1/(2*(3+4*k+7*t+8*k*t)*(1+k)) + 1/((1+k)*(2*t+1))
+ 1/(2*(1+k)*(2*t+1)*(3+4*k+7*t+8*k*t)).

Conventions:
* Formalized: the displayed decomposition, for every pair of nonnegative integers `k`, `t`,
  with `p = 3 + 4k + 7t + 8kt`, read in `ℚ`, together with positivity of `p` and of the three
  denominators (so it is a decomposition into unit fractions with positive integer
  denominators).
* NOT formalized: the Erdős–Straus conjecture itself (quoted in the entry as motivation), the
  connection with Pythagorean triples, and the solutions with the largest `z` mentioned there.
  The same style is used for the sibling entry A213686.
-/

namespace OMA.S_oeis_a213687

/-- The values `3 + 4k + 7t + 8kt` listed in A213687. -/
def esValue (k t : ℕ) : ℕ := 3 + 4 * k + 7 * t + 8 * k * t

/-- The first denominator `2 p (1 + k)` of the displayed decomposition. -/
def den1 (k t : ℕ) : ℕ := 2 * esValue k t * (1 + k)

/-- The second denominator `(1 + k) (2t + 1)`. -/
def den2 (k t : ℕ) : ℕ := (1 + k) * (2 * t + 1)

/-- The third denominator `2 (1 + k) (2t + 1) p`. -/
def den3 (k t : ℕ) : ℕ := 2 * (1 + k) * (2 * t + 1) * esValue k t

/-- The Erdős–Straus decomposition displayed in A213687. -/
theorem main : ∀ k t : ℕ,
    0 < esValue k t ∧ 0 < den1 k t ∧ 0 < den2 k t ∧ 0 < den3 k t ∧
      (4 : ℚ) / esValue k t = 1 / den1 k t + 1 / den2 k t + 1 / den3 k t := by
  sorry

end OMA.S_oeis_a213687
