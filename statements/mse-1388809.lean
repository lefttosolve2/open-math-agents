import Mathlib

/-!
# (2n)!/(n!(n+1)!) is a natural number

The question asks to prove that `(2n)!/(n!(n+1)!)` is a natural number for every natural `n`.
Formalized as the divisibility `n!·(n+1)! ∣ (2n)!` in ℕ.

Source: https://math.stackexchange.com/questions/1388809
-/

namespace OMA.S_mse_1388809

theorem main : ∀ n : ℕ, Nat.factorial n * Nat.factorial (n + 1) ∣ Nat.factorial (2 * n) := by
  sorry

end OMA.S_mse_1388809
