import Mathlib

/-!
# n^17 - n is divisible by 10 for every natural number n

The question asks for all natural numbers `n` for which `n^17 - n` is divisible by 10. The answer is: all of them. Formalized as `10 ∣ n^17 - n` for every `n : ℕ` (here `n ≤ n^17`, so the subtraction is the usual one).

Source: https://math.stackexchange.com/questions/1860162
-/

namespace OMA.S_mse_1860162

theorem main : ∀ n : ℕ, 10 ∣ n ^ 17 - n := by
  sorry

end OMA.S_mse_1860162
