import Mathlib

/-!
# a^(2^(k−2)) ≡ 1 (mod 2^k) for odd a and k ≥ 3

The question asks: let `a ∈ ℤ` be odd; prove that `a^(2^(k−2)) ≡ 1 (mod 2^k)` for all `k ≥ 3`.
Formalized here as `2^k ∣ a^(2^(k−2)) − 1`.

Source: https://math.stackexchange.com/questions/66043
-/

namespace OMA.S_mse_66043

theorem main : ∀ a : ℤ, Odd a → ∀ k : ℕ, 3 ≤ k → (2 : ℤ) ^ k ∣ a ^ (2 ^ (k - 2)) - 1 := by
  sorry

end OMA.S_mse_66043
