import Mathlib

/-!
# 3, 5, 7 is the only prime triplet p, p + 2, p + 4

The question asks whether there are other lists of three primes `p, p + 2, p + 4` besides `3, 5, 7`. The answer is no: one of the three is divisible by `3`.

Source: https://math.stackexchange.com/questions/1896243
-/

namespace OMA.S_mse_1896243

theorem main : ∀ p : ℕ, (p.Prime ∧ (p + 2).Prime ∧ (p + 4).Prime) ↔ p = 3 := by
  sorry

end OMA.S_mse_1896243
