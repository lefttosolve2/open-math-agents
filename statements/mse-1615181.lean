import Mathlib

/-!
# a⁵ + b⁵ + c⁵ ≥ a³bc + ab³c + abc³

The question asks for a proof that `a⁵ + b⁵ + c⁵ ≥ a³bc + ab³c + abc³` for positive reals.
Formalized here: for positive reals `a, b, c`, that inequality.

Source: https://math.stackexchange.com/questions/1615181
-/

namespace OMA.S_mse_1615181

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a ^ 3 * b * c + a * b ^ 3 * c + a * b * c ^ 3 ≤ a ^ 5 + b ^ 5 + c ^ 5 := by
  sorry

end OMA.S_mse_1615181
