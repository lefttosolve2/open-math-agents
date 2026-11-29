import Mathlib

/-!
# An integer solution of the auxiliary quartic obtained from 1 + 3x^3 + x y^2 + 6 y z^2 = 0

Question: are there integers x, y, z with 1 + 3 x^3 + x y^2 + 6 y z^2 = 0 ? The asker notes that
substituting t = x y gives the equation x + 3 x^4 + t^2 + 6 t z^2 = 0 (equation (2)), which is
solvable in integers, for example x = -2359, t = -375074, z = 6430, and that for this solution x
is not a divisor of t (so it does not come from a solution of the original equation).

Formalized here: only this explicit example. The triple (-2359, -375074, 6430) satisfies
equation (2) and x does not divide t. The open question about the original equation (1) is NOT
formalized.

Source: https://mathoverflow.net/questions/466803
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_466803

theorem main : ∃ x t z : ℤ,
    x + 3 * x ^ 4 + t ^ 2 + 6 * t * z ^ 2 = 0 ∧ ¬ x ∣ t := by sorry

end OMA.S_mo_466803
