import Mathlib

/-!
# (2^n)! is divisible by 2^(2^n - 1) but not by 2^(2^n)

The question asks to prove that for all `n ∈ ℕ`, `(2^n)!` is divisible by `2^(2^n - 1)` and is not divisible by `2^(2^n)`.

Source: https://math.stackexchange.com/questions/1604658
-/

namespace OMA.S_mse_1604658

theorem main : ∀ n : ℕ, 2 ^ (2 ^ n - 1) ∣ Nat.factorial (2 ^ n) ∧ ¬ 2 ^ (2 ^ n) ∣ Nat.factorial (2 ^ n) := by
  sorry

end OMA.S_mse_1604658
