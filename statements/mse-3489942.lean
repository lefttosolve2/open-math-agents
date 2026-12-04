import Mathlib

/-!
# n^n > 2^(n+1) for n >= 3

The question asks to prove `n^n > 2^{n+1}` for every natural number `n ≥ 3`.
Formalized here for natural `n ≥ 3`.

Source: https://math.stackexchange.com/questions/3489942
-/

namespace OMA.S_mse_3489942

theorem main : ∀ n : ℕ, 3 ≤ n → 2 ^ (n + 1) < n ^ n := by
  sorry

end OMA.S_mse_3489942
