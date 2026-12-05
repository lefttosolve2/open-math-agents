import Mathlib

/-!
# n^n ≥ 2^(n-1) n!

The question asks to prove `n^n ≥ 2^(n-1) n!`.
Formalized here for every natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/493419
-/

namespace OMA.S_mse_493419

theorem main : ∀ n : ℕ, 1 ≤ n → n ^ n ≥ 2 ^ (n - 1) * Nat.factorial n := by
  sorry

end OMA.S_mse_493419
