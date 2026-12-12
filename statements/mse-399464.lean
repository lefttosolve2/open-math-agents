import Mathlib

/-!
# Alternating sum of k C(n,k) is zero

The question asks to prove `∑_{k=1}^{n} (-1)^{k+1} k·C(n,k) = 0`.
At `n = 1` the sum is `1`, so the identity is formalized here with the added hypothesis `n ≥ 2`, over `ℤ`.

Source: https://math.stackexchange.com/questions/399464
-/

namespace OMA.S_mse_399464

theorem main : ∀ n : ℕ, 2 ≤ n → (∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k + 1) * k * (n.choose k : ℤ)) = 0 := by
  sorry

end OMA.S_mse_399464
