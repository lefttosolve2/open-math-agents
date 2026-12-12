import Mathlib

/-!
# If a^k ≡ 1 mod n for some k ≥ 1 then gcd(a, n) = 1

If `k ≥ 1` and `a^k ≡ 1 (mod n)`, then `gcd(a, n) = 1`.

Source: https://math.stackexchange.com/questions/1903307
-/

namespace OMA.S_mse_1903307

theorem main : ∀ a n k : ℕ, 1 ≤ k → a ^ k ≡ 1 [MOD n] → Nat.gcd a n = 1 := by
  sorry

end OMA.S_mse_1903307
