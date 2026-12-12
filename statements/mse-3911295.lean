import Mathlib

/-!
# If a^7 and a^12 are rational then a is rational

The question asks for a proof that a real `a` with `a^7, a^12 ∈ Q` is rational.
Formalized here: if `a ^ 7` and `a ^ 12` are casts of rationals then `a` is the cast of a rational.

Source: https://math.stackexchange.com/questions/3911295
-/

namespace OMA.S_mse_3911295

theorem main : ∀ a : ℝ, (∃ q : ℚ, a ^ 7 = q) → (∃ q : ℚ, a ^ 12 = q) → ∃ q : ℚ, a = q := by
  sorry

end OMA.S_mse_3911295
