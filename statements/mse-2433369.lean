import Mathlib

/-!
# If a³ + b³ + c³ = (a + b + c)³, then a^{2n+1} + b^{2n+1} + c^{2n+1} = (a + b + c)^{2n+1}

The question: for real `a, b, c` and `n ∈ ℕ` with `a³ + b³ + c³ = (a + b + c)³`, show `a^{2n+1} + b^{2n+1} + c^{2n+1} = (a + b + c)^{2n+1}`. The hypothesis is `3(a + b)(b + c)(c + a) = 0`; if, say, `b = −a`, odd powers of `a` and `b` cancel and both sides equal `c^{2n+1}`.

Source: https://math.stackexchange.com/questions/2433369
-/

namespace OMA.S_mse_2433369

theorem main : ∀ (a b c : ℝ) (n : ℕ), a ^ 3 + b ^ 3 + c ^ 3 = (a + b + c) ^ 3 → a ^ (2 * n + 1) + b ^ (2 * n + 1) + c ^ (2 * n + 1) = (a + b + c) ^ (2 * n + 1) := by
  sorry

end OMA.S_mse_2433369
