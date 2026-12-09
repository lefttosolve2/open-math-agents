import Mathlib

/-!
# Uniqueness of the positive solution of a cyclic system of four equations
Source: https://mathoverflow.net/questions/463096

The asker considers four equations in positive reals x1, x2, x3, x4, each of the form
`2 + (sum of the other three) + (product of the other three) - 2 * (sum of x_j / sqrt (x_i x_j)) = 0`,
and asks why the system should have only one solution (x1 = x2 = x3 = x4 = 1).
The claim below states precisely that, for positive reals, the system holds if and only if
all four variables equal 1. The proof substitutes x_i = y_i^2: every equation then says that y_i is a
root of the same quartic, and subtracting two such equations gives an explicit relation that
rules out any two different values.
-/

namespace OMA.S_mo_463096

theorem main : ∀ x₁ x₂ x₃ x₄ : ℝ,
    (0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧ 0 < x₄ ∧
      2 + x₂ + x₃ + x₄ + x₂ * x₃ * x₄
        - 2 * (x₂ / Real.sqrt (x₁ * x₂) + x₃ / Real.sqrt (x₁ * x₃) + x₄ / Real.sqrt (x₁ * x₄)) = 0 ∧
      2 + x₁ + x₃ + x₄ + x₁ * x₃ * x₄
        - 2 * (x₁ / Real.sqrt (x₁ * x₂) + x₃ / Real.sqrt (x₂ * x₃) + x₄ / Real.sqrt (x₂ * x₄)) = 0 ∧
      2 + x₁ + x₂ + x₄ + x₁ * x₂ * x₄
        - 2 * (x₁ / Real.sqrt (x₁ * x₃) + x₂ / Real.sqrt (x₂ * x₃) + x₄ / Real.sqrt (x₃ * x₄)) = 0 ∧
      2 + x₁ + x₂ + x₃ + x₁ * x₂ * x₃
        - 2 * (x₁ / Real.sqrt (x₁ * x₄) + x₂ / Real.sqrt (x₂ * x₄) + x₃ / Real.sqrt (x₃ * x₄)) = 0)
    ↔ (x₁ = 1 ∧ x₂ = 1 ∧ x₃ = 1 ∧ x₄ = 1) := by
  sorry

end OMA.S_mo_463096
