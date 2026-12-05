import Mathlib

/-!
# x ≡ 1 (mod mᵏ), k > 0 ⟹ xᵐ ≡ 1 (mod mᵏ⁺¹)

The question: show that for `k > 0` and `m ≥ 1`, `x ≡ 1 (mod mᵏ)` implies `xᵐ ≡ 1 (mod mᵏ⁺¹)`. The proof factors `xᵐ − 1 = (1 + x + ⋯ + xᵐ⁻¹)(x − 1)`, where `mᵏ ∣ x − 1` and `m` divides the first factor.

Source: https://math.stackexchange.com/questions/309674
-/

namespace OMA.S_mse_309674

theorem main : ∀ x : ℤ, ∀ m k : ℕ, 0 < k → 1 ≤ m → x ≡ 1 [ZMOD (m : ℤ) ^ k] → x ^ m ≡ 1 [ZMOD (m : ℤ) ^ (k + 1)] := by
  sorry

end OMA.S_mse_309674
