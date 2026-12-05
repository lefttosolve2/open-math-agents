import Mathlib

/-!
# 1/2 + 2/3 + ... + n/(n+1) < n^2/(n+1) for n >= 2

The question asks to prove `1/2 + 2/3 + 3/4 + ⋯ + n/(n+1) < n^2/(n+1)` by induction for `n ≥ 2`.
Formalized here for natural `n ≥ 2`, in the rationals.

Source: https://math.stackexchange.com/questions/2165688
-/

namespace OMA.S_mse_2165688

theorem main : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Finset.Icc 1 n, (k : ℚ) / (k + 1) < (n : ℚ) ^ 2 / (n + 1) := by
  sorry

end OMA.S_mse_2165688
