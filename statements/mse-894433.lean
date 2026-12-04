import Mathlib

/-!
# k^φ(l) + l^φ(k) ≡ 1 (mod lk) when gcd(l, k) = 1

The question asks to prove `k^φ(l) + l^φ(k) ≡ 1 (mod lk)` when `gcd(l, k) = 1`.
Formalized here for positive naturals `k, l` with `Nat.totient`.

Source: https://math.stackexchange.com/questions/894433
-/

namespace OMA.S_mse_894433

theorem main : ∀ k l : ℕ, 0 < k → 0 < l → Nat.Coprime l k → k ^ Nat.totient l + l ^ Nat.totient k ≡ 1 [MOD l * k] := by
  sorry

end OMA.S_mse_894433
