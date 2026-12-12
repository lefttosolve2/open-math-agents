import Mathlib

/-!
# 7 divides 1 + 2^(2^n) + 2^(2^(n+1))

The question asks to prove that `7 ∣ 1 + 2^(2^n) + 2^(2^(n+1))`. Formalized for every natural `n`.

Source: https://math.stackexchange.com/questions/1288232
-/

namespace OMA.S_mse_1288232

theorem main : ∀ n : ℕ, 7 ∣ 1 + 2 ^ (2 ^ n) + 2 ^ (2 ^ (n + 1)) := by
  sorry

end OMA.S_mse_1288232
