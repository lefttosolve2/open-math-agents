import Mathlib

/-!
# 1+ac+ab+3a ≤ b+c+abc+3bc under 1 ≤ a ≤ bc, 1 ≤ b ≤ ac, 1 ≤ c ≤ ab

The question asks to show `1+ac+ab+3a ≤ b+c+abc+3bc` if `1 ≤ a ≤ bc`, `1 ≤ b ≤ ac`, `1 ≤ c ≤ ab`.
Formalized here for real `a, b, c`.

Source: https://math.stackexchange.com/questions/92608
-/

namespace OMA.S_mse_92608

theorem main : ∀ a b c : ℝ, 1 ≤ a → a ≤ b * c → 1 ≤ b → b ≤ a * c → 1 ≤ c → c ≤ a * b → 1 + a * c + a * b + 3 * a ≤ b + c + a * b * c + 3 * b * c := by
  sorry

end OMA.S_mse_92608
