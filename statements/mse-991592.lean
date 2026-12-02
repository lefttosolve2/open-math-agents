import Mathlib

/-!
# n^2 - n + 17 is not prime for all n

The question asks whether `n^2 - n + 17` is prime for all `n`.
Formalized here: it is not the case that `Nat.Prime (n ^ 2 - n + 17)` holds for every natural number `n` (the value at `n = 17` is `17 ^ 2`).

Source: https://math.stackexchange.com/questions/991592
-/

namespace OMA.S_mse_991592

theorem main : ¬ ∀ n : ℕ, Nat.Prime (n ^ 2 - n + 17) := by
  sorry

end OMA.S_mse_991592
