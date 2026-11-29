import Mathlib

/-!
# A counterexample for interpolation on the unit disk

Take q = 2 and f(z) = z² in the question. The first interpolation polynomial
is Q₁(z) = 3z - 2, since it agrees with f at 1 and 2. On the unit disk,
|f| is at most 1, while |Q₁(-1)| is larger than 1. Thus the proposed
inequality fails in this explicit polynomial case.

Source: https://mathoverflow.net/questions/233766
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_233766

theorem main :
    (∀ z : ℂ, ‖z‖ ≤ 1 → ‖z ^ 2‖ ≤ 1) ∧
    (3 * (1 : ℂ) - 2 = (1 : ℂ) ^ 2 ∧
      3 * (2 : ℂ) - 2 = (2 : ℂ) ^ 2) ∧
    ‖3 * (-1 : ℂ) - 2‖ > 1 := by sorry

end OMA.S_mo_233766