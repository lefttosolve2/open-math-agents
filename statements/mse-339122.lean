import Mathlib

/-!
# n ∣ φ(aⁿ − 1)

The question asks to prove or disprove that `φ(aⁿ − 1)` is divisible by `n`. Answer: it is, for all integers `a ≥ 2` and `n ≥ 1` (the order of `a` modulo `aⁿ − 1` is `n`).

Source: https://math.stackexchange.com/questions/339122
-/

namespace OMA.S_mse_339122

theorem main : ∀ a n : ℕ, 2 ≤ a → 1 ≤ n → n ∣ Nat.totient (a ^ n - 1) := by
  sorry

end OMA.S_mse_339122
