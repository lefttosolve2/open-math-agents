import Mathlib

/-!
# A389354: uniqueness for reduced principal Markoff forms

Source: https://oeis.org/A389354
Credit: @Summer77778888

The conjecture in the OEIS comment concerns A002559, the increasing sequence of all
Markoff numbers, with offset 1. A Markoff number occurs as the largest entry of a
positive Markoff triple. The preceding comment gives the coefficient b(n) = 3*m(n) - 2.

A proper representation means a primitive integer pair, with gcd 1. For every
n ≥ 3, the conjecture asserts existence and uniqueness of a proper representation
of -m(n)^2 by the reduced principal form in the specified range.
-/

namespace OMA.S_oeis_a389354

/-- A largest entry of a positive Markoff triple, written in increasing order. -/
def IsMarkoffNumber (m : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ m ∧ x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m

/-- A002559 with its OEIS offset of 1. -/
noncomputable def markoffNumber (n : ℕ) : ℕ :=
  Nat.nth IsMarkoffNumber (n - 1)

/-- The coefficient of the reduced principal form for the nth Markoff number. -/
noncomputable def b (n : ℕ) : ℤ :=
  3 * (markoffNumber n : ℤ) - 2

/-- The reduced principal indefinite binary quadratic Markoff form. -/
noncomputable def Fp (n : ℕ) (x y : ℤ) : ℤ :=
  x ^ 2 + b n * x * y - b n * y ^ 2

theorem main : ∀ n : ℕ, 3 ≤ n →
    ∃! p : ℤ × ℤ, Int.gcd p.1 p.2 = 1 ∧
      Fp n p.1 p.2 = -((markoffNumber n : ℤ) ^ 2) ∧
      p.1 < 0 ∧ 1 ≤ p.2 ∧ p.2 - p.1 < (markoffNumber n : ℤ) := by
  sorry

end OMA.S_oeis_a389354
