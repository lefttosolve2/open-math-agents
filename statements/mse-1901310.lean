import Mathlib

/-!
# 1 − 4 + 9 − ⋯ + (−1)^{n+1} n² = (−1)^{n+1}(1 + 2 + ⋯ + n)

The question: from `1 = 1`, `1 − 4 = −(1 + 2)`, `1 − 4 + 9 = 1 + 2 + 3`, `1 − 4 + 9 − 16 = −(1 + 2 + 3 + 4)`, find the law and prove it by induction. The law proposed there is `∑_{k=1}^{n} (−1)^{k+1} k² = (−1)^{n+1} ∑_{k=1}^{n} k`; it is stated here over `ℚ` for every natural `n`. Proof: the right side equals `(−1)^{n+1} n(n+1)/2`, and that closed form follows by induction.

Source: https://math.stackexchange.com/questions/1901310
-/

namespace OMA.S_mse_1901310

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k + 1) * (k : ℚ) ^ 2 = (-1 : ℚ) ^ (n + 1) * ∑ k ∈ Finset.Icc 1 n, (k : ℚ) := by
  sorry

end OMA.S_mse_1901310
