import Mathlib

/-!
# a, b, c, d in G.P. ⟹ 1/(ab) + 1/(cd) > 2(1/(bd) + 1/(ac) − 1/(ad))

The question: `a, b, c, d` are positive terms of a geometric progression; prove that `1/(ab) + 1/(cd) > 2(1/(bd) + 1/(ac) − 1/(ad))`.
Formalized with `b = ar`, `c = ar²`, `d = ar³`, `a, r > 0`. The hypothesis `r ≠ 1` is added: for a constant progression the two sides are equal.

Source: https://math.stackexchange.com/questions/3092180
-/

namespace OMA.S_mse_3092180

theorem main : ∀ a r : ℝ, 0 < a → 0 < r → r ≠ 1 → 1 / (a * (a * r)) + 1 / (a * r ^ 2 * (a * r ^ 3)) > 2 * (1 / (a * r * (a * r ^ 3)) + 1 / (a * (a * r ^ 2)) - 1 / (a * (a * r ^ 3))) := by
  sorry

end OMA.S_mse_3092180
