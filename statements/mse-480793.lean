import Mathlib

/-!
# If gcd(n, 10) = 1 then n¹⁰¹ ≡ n (mod 1000)

The question asks to prove that if `n` is coprime to `10` then `n¹⁰¹ ≡ n (mod 1000)`.
Formalized here for natural `n`.

Source: https://math.stackexchange.com/questions/480793
-/

namespace OMA.S_mse_480793

theorem main : ∀ n : ℕ, Nat.Coprime n 10 → n ^ 101 ≡ n [MOD 1000] := by
  sorry

end OMA.S_mse_480793
