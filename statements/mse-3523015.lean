import Mathlib

/-!
# If a² + b² = c² and c − b = 1 then a is odd, 4 ∣ b and c ∣ aᵇ + bᵃ

The question asks: given natural numbers `a`, `b`, `c` with `a² + b² = c²` and `c − b = 1`, prove that `a` is odd, `b` is divisible by `4`, and `aᵇ + bᵃ` is divisible by `c`.

Source: https://math.stackexchange.com/questions/3523015
-/

namespace OMA.S_mse_3523015

theorem main : ∀ a b c : ℕ, a ^ 2 + b ^ 2 = c ^ 2 → c - b = 1 → Odd a ∧ 4 ∣ b ∧ c ∣ a ^ b + b ^ a := by
  sorry

end OMA.S_mse_3523015
