import Mathlib

/-!
# No constant C(p) with aᵖ − bᵖ ≤ C(p)(a − b)ᵖ for p ≥ 2

The question: is there a constant `C = C(p)` such that `aᵖ − bᵖ ≤ C(p)(a − b)ᵖ` for all `a, b > 0`, with `p ∈ ℕ`? Answer: no for every `p ≥ 2` (take `a = b + 1` with `b` large). (For `p = 1`, `C = 1` works.)

Source: https://math.stackexchange.com/questions/152532
-/

namespace OMA.S_mse_152532

theorem main : ∀ p : ℕ, 2 ≤ p → ¬ ∃ C : ℝ, ∀ a b : ℝ, 0 < a → 0 < b → a ^ p - b ^ p ≤ C * (a - b) ^ p := by
  sorry

end OMA.S_mse_152532
