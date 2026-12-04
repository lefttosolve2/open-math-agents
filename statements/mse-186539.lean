import Mathlib

/-!
# 2^(pq) - 1 = (2^p - 1)(sum of 2^(pi), i < q)

The question asks to prove `2^{pq} - 1 = (2^p - 1) · Σ_{i=0}^{q-1} 2^{pi}` for natural numbers `p`, `q`.

Source: https://math.stackexchange.com/questions/186539
-/

namespace OMA.S_mse_186539

theorem main : ∀ p q : ℕ, 2 ^ (p * q) - 1 = (2 ^ p - 1) * ∑ i ∈ Finset.range q, 2 ^ (p * i) := by
  sorry

end OMA.S_mse_186539
