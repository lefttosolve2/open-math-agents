import Mathlib

/-!
# A root ω of aω³ + bω² + cω + d with a, b, c, d > 0 has |ω| ≤ max(b/a, c/b, d/c)

The question: `ω` is a complex number with `aω³ + bω² + cω + d = 0`, where `a, b, c, d` are positive reals; prove `|ω| ≤ max(b/a, c/b, d/c)`. With `r` the maximum, `(ω − r)(aω³ + bω² + cω + d) = 0` gives `aω⁴ = (ra − b)ω³ + (rb − c)ω² + (rc − d)ω + rd` with nonnegative coefficients. If `x = |ω| > r`, taking norms gives `(x − r)(ax³ + bx² + cx + d) ≤ 0`, a contradiction.

Source: https://math.stackexchange.com/questions/3465542
-/

namespace OMA.S_mse_3465542

theorem main : ∀ (a b c d : ℝ) (ω : ℂ), 0 < a → 0 < b → 0 < c → 0 < d → (a : ℂ) * ω ^ 3 + (b : ℂ) * ω ^ 2 + (c : ℂ) * ω + (d : ℂ) = 0 → ‖ω‖ ≤ max (b / a) (max (c / b) (d / c)) := by
  sorry

end OMA.S_mse_3465542
