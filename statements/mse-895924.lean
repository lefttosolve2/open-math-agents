import Mathlib

/-!
# (1-a)(1-b)(1-c)(1-d) >= abcd when a^2+b^2+c^2+d^2 = 1

The question asks to prove that for non-negative reals `a, b, c, d` with `a^2 + b^2 + c^2 + d^2 = 1`, `(1-a)(1-b)(1-c)(1-d) ≥ abcd`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/895924
-/

namespace OMA.S_mse_895924

theorem main : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 → a * b * c * d ≤ (1 - a) * (1 - b) * (1 - c) * (1 - d) := by
  sorry

end OMA.S_mse_895924
