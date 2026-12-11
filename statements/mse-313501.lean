import Mathlib

/-!
# a^(2^n) ≡ 1 mod 2^(n+2) for odd a

The question asks to prove `a^(2^n) ≡ 1 (mod 2^(n+2))`. The question leaves the hypotheses implicit; the statement assumes `a` is an odd integer and `n ≥ 1` (for `n = 0` it would say `a ≡ 1 (mod 4)`, which fails for `a = 3`).

Source: https://math.stackexchange.com/questions/313501
-/

namespace OMA.S_mse_313501

theorem main : ∀ a : ℤ, Odd a → ∀ n : ℕ, 1 ≤ n → (2 : ℤ) ^ (n + 2) ∣ a ^ (2 ^ n) - 1 := by
  sorry

end OMA.S_mse_313501
