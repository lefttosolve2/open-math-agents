import Mathlib

/-!
# 2^n ≥ (n+1)^2 exactly for n = 0 and n ≥ 6

The question asks for all natural numbers `n` with `2^n ≥ (n+1)^2`.
Formalized here as: `(n+1)^2 ≤ 2^n` if and only if `n = 0` or `n ≥ 6`.

Source: https://math.stackexchange.com/questions/878731
-/

namespace OMA.S_mse_878731

theorem main : ∀ n : ℕ, (n + 1) ^ 2 ≤ 2 ^ n ↔ n = 0 ∨ 6 ≤ n := by
  sorry

end OMA.S_mse_878731
