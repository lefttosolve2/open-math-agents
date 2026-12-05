import Mathlib

/-!
# (n+1)^(n-1) <= n^n for each natural n

The question asks to prove `(n+1)^{n-1} ≤ n^n` for each natural `n`.
Formalized here for natural `n ≥ 1`, so that the exponent `n - 1` is a natural number.

Source: https://math.stackexchange.com/questions/631792
-/

namespace OMA.S_mse_631792

theorem main : ∀ n : ℕ, 1 ≤ n → (n + 1) ^ (n - 1) ≤ n ^ n := by
  sorry

end OMA.S_mse_631792
