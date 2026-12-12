import Mathlib

/-!
# A point z in [0,1] splitting |x − y| ≤ a + b

The question asks: if `x, y ∈ [0, 1]`, `a, b ≥ 0` and `|x - y| ≤ a + b`, show there exists `z ∈ [0, 1]` with `|x - z| ≤ a` and `|z - y| ≤ b`.

Source: https://math.stackexchange.com/questions/3065637
-/

namespace OMA.S_mse_3065637

theorem main : ∀ x y a b : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ a → 0 ≤ b → |x - y| ≤ a + b → ∃ z : ℝ, (0 ≤ z ∧ z ≤ 1) ∧ |x - z| ≤ a ∧ |z - y| ≤ b := by
  sorry

end OMA.S_mse_3065637
