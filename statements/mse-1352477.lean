import Mathlib

/-!
# (2n)! / (n! · 2^n) is an integer

The question asks to show that `(2n)! / (n! · 2^n)` is an integer for `n ≥ 0`, i.e. `n! · 2^n ∣ (2n)!`.

Source: https://math.stackexchange.com/questions/1352477
-/

namespace OMA.S_mse_1352477

theorem main : ∀ n : ℕ, Nat.factorial n * 2 ^ n ∣ Nat.factorial (2 * n) := by
  sorry

end OMA.S_mse_1352477
