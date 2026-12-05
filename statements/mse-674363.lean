import Mathlib

/-!
# 1 - 1/2 + ... + 1/(2n-1) - 1/(2n) = 1/(n+1) + ... + 1/(2n)

The question asks to prove by induction that `1 - 1/2 + 1/3 - 1/4 + ⋯ + 1/(2n-1) - 1/(2n) = 1/(n+1) + 1/(n+2) + ⋯ + 1/(2n)`.
Formalized here for every natural `n`, writing the left side as `∑_{k=1}^{2n} (-1)^{k+1}/k`, in the rationals.

Source: https://math.stackexchange.com/questions/674363
-/

namespace OMA.S_mse_674363

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℚ) ^ (k + 1) / k = ∑ k ∈ Finset.Icc (n + 1) (2 * n), (1 : ℚ) / k := by
  sorry

end OMA.S_mse_674363
