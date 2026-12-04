import Mathlib

/-!
# 3(a³+b³+c³) > (a+b+c)(a²+b²+c²) for positive, not all equal

The question asks: let `a, b, c` be positive, not equal. Prove `3(a^3 + b^3 + c^3) > (a+b+c)(a^2+b^2+c^2)`.
Formalized here over the reals, reading "not equal" as "not all three equal" (the weakest reading, so the strongest claim).

Source: https://math.stackexchange.com/questions/49211
-/

namespace OMA.S_mse_49211

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → ¬ (a = b ∧ b = c) → 3 * (a ^ 3 + b ^ 3 + c ^ 3) > (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  sorry

end OMA.S_mse_49211
