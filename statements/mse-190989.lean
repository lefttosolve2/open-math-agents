import Mathlib

/-!
# If m divides (m-1)! + 1 then m is prime

The question asks for a proof that if `(m - 1)! + 1` is divisible by `m` then `m` is prime.
Formalized here: for a natural number `m > 1`, if `m ∣ (m - 1)! + 1` then `m.Prime`.

Source: https://math.stackexchange.com/questions/190989
-/

namespace OMA.S_mse_190989

theorem main : ∀ m : ℕ, 1 < m → m ∣ Nat.factorial (m - 1) + 1 → m.Prime := by
  sorry

end OMA.S_mse_190989
