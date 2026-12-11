import Mathlib

/-!
# min(a,b,d) ≤ (ac - bd)/(a - b + c - d) ≤ max(a,b,d) under either zigzag ordering

The question assumes one of: (1) `a > b, b < c, c > d, d < a`, or (2) `a < b, b > c, c < d, d > a`, and asks to show `min(a,b,d) ≤ (ac - bd)/(a - b + c - d) ≤ max(a,b,d)`.
Formalized for real `a, b, c, d` with the two cases as a disjunction.

Source: https://math.stackexchange.com/questions/4167330
-/

namespace OMA.S_mse_4167330

theorem main : ∀ a b c d : ℝ, (b < a ∧ b < c ∧ d < c ∧ d < a) ∨ (a < b ∧ c < b ∧ c < d ∧ a < d) → min (min a b) d ≤ (a * c - b * d) / (a - b + c - d) ∧ (a * c - b * d) / (a - b + c - d) ≤ max (max a b) d := by
  sorry

end OMA.S_mse_4167330
