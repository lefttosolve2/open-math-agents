import Mathlib

/-!
# Σ 2^(k+1) C(n,k)/(k+1) = (3^(n+1) − 1)/(n+1)

The question asks to compute `2·C(n,0) + 2²·C(n,1)/2 + 2³·C(n,2)/3 + ⋯ + 2^(n+1)·C(n,n)/(n+1)`. The sum equals `(3^(n+1) − 1)/(n+1)`.
Formalized here over ℚ for every natural `n`.

Source: https://math.stackexchange.com/questions/3764054
-/

namespace OMA.S_mse_3764054

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (2 : ℚ) ^ (k + 1) * (n.choose k : ℚ) / (k + 1) = (3 ^ (n + 1) - 1) / (n + 1) := by
  sorry

end OMA.S_mse_3764054
