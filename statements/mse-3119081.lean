import Mathlib

/-!
# 5^n + 6^n and 5^(n+1) + 6^(n+1) are coprime

The question asks for a proof, using Bézout's identity, that `5^n + 6^n` and `5^(n+1) + 6^(n+1)` are coprime.
Formalized here: `Nat.Coprime (5 ^ n + 6 ^ n) (5 ^ (n + 1) + 6 ^ (n + 1))` for every `n`.

Source: https://math.stackexchange.com/questions/3119081
-/

namespace OMA.S_mse_3119081

theorem main : ∀ n : ℕ, Nat.Coprime (5 ^ n + 6 ^ n) (5 ^ (n + 1) + 6 ^ (n + 1)) := by
  sorry

end OMA.S_mse_3119081
