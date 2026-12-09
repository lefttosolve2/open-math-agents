import Mathlib

/-!
# a, b, c ≥ 2 ⟹ (a³ + b)(b³ + c)(c³ + a) ≥ 125abc

The question asks: for `a ≥ 2`, `b ≥ 2` and `c ≥ 2`, prove that `(a³ + b)(b³ + c)(c³ + a) ≥ 125abc`.
Formalized here for real `a`, `b`, `c`.

Source: https://math.stackexchange.com/questions/2930755
-/

namespace OMA.S_mse_2930755

theorem main : ∀ a b c : ℝ, 2 ≤ a → 2 ≤ b → 2 ≤ c → (a ^ 3 + b) * (b ^ 3 + c) * (c ^ 3 + a) ≥ 125 * a * b * c := by
  sorry

end OMA.S_mse_2930755
