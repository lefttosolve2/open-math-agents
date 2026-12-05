import Mathlib

/-!
# C(n, k) ≤ n^k

The question asks to prove the binomial inequality `C(n, k) ≤ n^k`.
Formalized here for natural numbers.

Source: https://math.stackexchange.com/questions/2993656
-/

namespace OMA.S_mse_2993656

theorem main : ∀ n k : ℕ, Nat.choose n k ≤ n ^ k := by
  sorry

end OMA.S_mse_2993656
