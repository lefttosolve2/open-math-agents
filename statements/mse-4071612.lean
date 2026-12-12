import Mathlib

/-!
# (10^n - 1)/(9n) is an integer for n = 3^k

The question asks for a proof that `(10^n - 1)/(9n)` is an integer when `n = 3^k`.
Formalized here: for every `k : ℕ`, `9 * 3 ^ k ∣ 10 ^ (3 ^ k) - 1` in `ℤ`.

Source: https://math.stackexchange.com/questions/4071612
-/

namespace OMA.S_mse_4071612

theorem main : ∀ k : ℕ, (9 * 3 ^ k : ℤ) ∣ 10 ^ (3 ^ k) - 1 := by
  sorry

end OMA.S_mse_4071612
