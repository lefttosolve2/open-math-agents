import Mathlib

/-!
# gcd(30m + 5, 11m + 4) divides 65, and the least m giving 65 is 41

The question asks to show that `gcd(30m + 5, 11m + 4) ∣ 65` for every natural `m`, and to find the least `m ∈ ℕ` with `gcd(30m + 5, 11m + 4) = 65`. The answer is `m = 41`.

Source: https://math.stackexchange.com/questions/1698125
-/

namespace OMA.S_mse_1698125

theorem main : (∀ m : ℕ, Nat.gcd (30 * m + 5) (11 * m + 4) ∣ 65) ∧ IsLeast {m : ℕ | Nat.gcd (30 * m + 5) (11 * m + 4) = 65} 41 := by
  sorry

end OMA.S_mse_1698125
