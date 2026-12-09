import Mathlib

/-!
# The greatest integer dividing p⁴ − 1 for every prime p > 5 is 240

The question (GRE practice): what is the greatest integer that divides `p⁴ − 1` for every prime `p > 5`? The answer is `240`. It divides every such `p⁴ − 1` (`p⁴ ≡ 1` modulo `16`, `3` and `5`), and any common divisor divides `7⁴ − 1 = 2400` and `11⁴ − 1 = 14640`, hence their gcd `240`.

Source: https://math.stackexchange.com/questions/40429
-/

namespace OMA.S_mse_40429

theorem main : (∀ p : ℕ, p.Prime → 5 < p → 240 ∣ p ^ 4 - 1) ∧ ∀ d : ℕ, (∀ p : ℕ, p.Prime → 5 < p → d ∣ p ^ 4 - 1) → d ≤ 240 := by
  sorry

end OMA.S_mse_40429
