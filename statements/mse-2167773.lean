import Mathlib

/-!
# Cancelling a common factor modulo n

If `ab ≡ ac (mod n)` and `d = gcd(a, n)`, then `b ≡ c (mod n/d)`.

Source: https://math.stackexchange.com/questions/2167773
-/

namespace OMA.S_mse_2167773

theorem main : ∀ n a b c : ℕ, 0 < n → a * b ≡ a * c [MOD n] → b ≡ c [MOD n / Nat.gcd a n] := by
  sorry

end OMA.S_mse_2167773
