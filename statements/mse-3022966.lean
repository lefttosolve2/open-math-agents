import Mathlib

/-!
# If a(x − a)² + b(x − b)² = 0 has exactly one solution and a, b ≠ 0, then |a| = |b|

The question: `a(x − a)² + b(x − b)² = 0` has one solution and `a, b ≠ 0`; prove `|a| = |b|`. "One solution" is read as exactly one real `x`. If `a + b = 0` this is immediate. Otherwise, with `c(a + b) = 2(a² + b²)`, `c − x` is a root whenever `x` is, so `c = 2x`; substituting gives `ab(a − b)² = 0`, so `a = b`.

Source: https://math.stackexchange.com/questions/3022966
-/

namespace OMA.S_mse_3022966

theorem main : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → (∃! x : ℝ, a * (x - a) ^ 2 + b * (x - b) ^ 2 = 0) → |a| = |b| := by
  sorry

end OMA.S_mse_3022966
