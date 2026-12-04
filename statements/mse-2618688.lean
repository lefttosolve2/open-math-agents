import Mathlib

/-!
# If n^2 + 1 is composite then n! + n^2 + 1 is composite

The question asks to prove that if `n^2 + 1` is composite then `n! + n^2 + 1` is composite.
Formalized here for positive `n` (so that `n^2 + 1 >= 2`): if `n^2 + 1` is not prime then `n! + n^2 + 1` is not prime. The number `n! + n^2 + 1` exceeds `1`, so not prime means composite.

Source: https://math.stackexchange.com/questions/2618688
-/

namespace OMA.S_mse_2618688

theorem main : ∀ n : ℕ, 0 < n → ¬ Nat.Prime (n ^ 2 + 1) → ¬ Nat.Prime (n.factorial + n ^ 2 + 1) := by
  sorry

end OMA.S_mse_2618688
