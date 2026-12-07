import Mathlib

/-!
# If a non-identity affine map x ↦ ax + b commutes with g and h, then g and h commute

The question (Isaacs): in the group of maps `x ↦ ax + b` (`a ≠ 0`) on `ℝ`, if `f` is not the identity and commutes with `g` and `h`, show that `g` and `h` commute. With `f = ax + b`, `g = cx + d`, `h = mx + n`, "not the identity" is `a ≠ 1 ∨ b ≠ 0`; the nonzero slopes are not needed. Commuting gives `d(a − 1) = b(c − 1)` and `n(a − 1) = b(m − 1)`. If `a ≠ 1` these give `n(c − 1) = d(m − 1)`; if `a = 1` then `b ≠ 0` forces `c = m = 1`.

Source: https://math.stackexchange.com/questions/324304
-/

namespace OMA.S_mse_324304

theorem main : ∀ a b c d m n : ℝ, (a ≠ 1 ∨ b ≠ 0) → (∀ x, a * (c * x + d) + b = c * (a * x + b) + d) → (∀ x, a * (m * x + n) + b = m * (a * x + b) + n) → ∀ x, c * (m * x + n) + d = m * (c * x + d) + n := by
  sorry

end OMA.S_mse_324304
