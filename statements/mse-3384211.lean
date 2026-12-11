import Mathlib

/-!
# All natural n with 10 ∣ n^10 + 1

The question asks to determine all natural numbers `n` such that `10` divides `n^10 + 1`. The answer is `n ≡ 3` or `n ≡ 7 (mod 10)`.

Source: https://math.stackexchange.com/questions/3384211
-/

namespace OMA.S_mse_3384211

theorem main : ∀ n : ℕ, 10 ∣ n ^ 10 + 1 ↔ n % 10 = 3 ∨ n % 10 = 7 := by
  sorry

end OMA.S_mse_3384211
