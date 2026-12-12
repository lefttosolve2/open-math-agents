import Mathlib

/-!
# If gcd(a, n) > 1 then a^k is not congruent to 1 mod n

The question asks for a proof that if `(a, n) = d > 1` and `k` is a positive integer then `a^k ≢ 1 (mod n)`.
Formalized here: for natural numbers `a n k` with `0 < k` and `1 < Nat.gcd a n`, `¬ a ^ k ≡ 1 [MOD n]`.

Source: https://math.stackexchange.com/questions/2237389
-/

namespace OMA.S_mse_2237389

theorem main : ∀ a n k : ℕ, 0 < k → 1 < Nat.gcd a n → ¬ a ^ k ≡ 1 [MOD n] := by
  sorry

end OMA.S_mse_2237389
