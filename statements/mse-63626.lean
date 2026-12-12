import Mathlib

/-!
# (n-1)^3 + n^3 ≠ (n+1)^3 for natural n

The question asks to prove that for all natural numbers `n`, `(n − 1)³ + n³ ≠ (n + 1)³`.
Formalized here for `n ≥ 1`, so that `n − 1` is the usual difference.

Source: https://math.stackexchange.com/questions/63626
-/

namespace OMA.S_mse_63626

theorem main : ∀ n : ℕ, 1 ≤ n → (n - 1) ^ 3 + n ^ 3 ≠ (n + 1) ^ 3 := by
  sorry

end OMA.S_mse_63626
