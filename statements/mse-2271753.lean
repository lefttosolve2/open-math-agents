import Mathlib

/-!
# If a prime p divides 16x⁴ + 1 then p ≡ 1 (mod 4)

The question asks why `p ∣ 16x⁴ + 1` implies `p ≡ 1 (mod 4)`.
Formalized here for a prime `p` and an integer `x`.

Source: https://math.stackexchange.com/questions/2271753
-/

namespace OMA.S_mse_2271753

theorem main : ∀ p : ℕ, p.Prime → ∀ x : ℤ, (p : ℤ) ∣ 16 * x ^ 4 + 1 → p % 4 = 1 := by
  sorry

end OMA.S_mse_2271753
