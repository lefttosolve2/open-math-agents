import Mathlib

/-!
# If gcd(m,n) = 1, m | x and n | x then mn | x

The question asks for a proof that if `gcd(m, n) = 1`, `m ∣ x` and `n ∣ x`, then `m n ∣ x`.
Formalized here: for natural numbers, `Nat.Coprime m n → m ∣ x → n ∣ x → m * n ∣ x`.

Source: https://math.stackexchange.com/questions/960800
-/

namespace OMA.S_mse_960800

theorem main : ∀ m n x : ℕ, Nat.Coprime m n → m ∣ x → n ∣ x → m * n ∣ x := by
  sorry

end OMA.S_mse_960800
