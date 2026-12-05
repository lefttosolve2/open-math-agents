import Mathlib

/-!
# n^8 + n + 1 is prime only for n = 1

The question asks to find all `n` for which `n^8 + n + 1` is prime. Formalized for natural numbers `n`; the answer is `n = 1`, since `n^2 + n + 1` divides `n^8 + n + 1`.

Source: https://math.stackexchange.com/questions/1584594
-/

namespace OMA.S_mse_1584594

theorem main : ∀ n : ℕ, (n ^ 8 + n + 1).Prime ↔ n = 1 := by
  sorry

end OMA.S_mse_1584594
