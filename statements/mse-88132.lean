import Mathlib

/-!
# 2^1 + 2^2 + ... + 2^n = 2(2^n - 1)

The question asks for an induction proof that `2^1 + 2^2 + ... + 2^n = 2(2^n - 1)`.
Formalized here: for every `n`, `∑_{i<n} 2^(i+1) + 2 = 2 · 2^n`.

Source: https://math.stackexchange.com/questions/88132
-/

namespace OMA.S_mse_88132

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ (i + 1) + 2 = 2 * 2 ^ n := by
  sorry

end OMA.S_mse_88132
