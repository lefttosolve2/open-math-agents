import Mathlib

/-!
# (1 − 1/4)(1 − 1/9)⋯(1 − 1/n²) = (n+1)/(2n)

The question: for `n ≥ 2`, prove that `(1 − 1/4)(1 − 1/9)(1 − 1/16)⋯(1 − 1/n²) = (n+1)/(2n)`. Formalized over the rationals, by induction on `n ≥ 2`: `(k+1)/(2k) · (1 − 1/(k+1)²) = (k+2)/(2(k+1))`.

Source: https://math.stackexchange.com/questions/663101
-/

namespace OMA.S_mse_663101

theorem main : ∀ n : ℕ, 2 ≤ n → (∏ k ∈ Finset.Icc 2 n, (1 - 1 / (k : ℚ) ^ 2) : ℚ) = ((n : ℚ) + 1) / (2 * (n : ℚ)) := by
  sorry

end OMA.S_mse_663101
