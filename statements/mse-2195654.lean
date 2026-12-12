import Mathlib

/-!
# x₁ = 3, xₙ₊₁ = 1/(4 − xₙ) is decreasing and stays in (0, 4)

The question: with `x₁ = 3` and `xₙ₊₁ = 1/(4 − xₙ)` for `n ≥ 1`, prove that the sequence is decreasing and bounded below by `0` and above by `4`, i.e. `0 < xₙ₊₁ < xₙ < 4`. The sequence is indexed by `ℕ`; `x 0` is unconstrained. Invariant for `n ≥ 1`: `0 < xₙ ≤ 3` and `xₙ² − 4xₙ + 1 < 0`; the second is preserved because `(1/(4−x))² − 4/(4−x) + 1 = (x² − 4x + 1)/(4−x)²`, and it is exactly `xₙ₊₁ < xₙ`.

Source: https://math.stackexchange.com/questions/2195654
-/

namespace OMA.S_mse_2195654

theorem main : ∀ x : ℕ → ℝ, x 1 = 3 → (∀ n, 1 ≤ n → x (n + 1) = 1 / (4 - x n)) → ∀ n, 1 ≤ n → 0 < x (n + 1) ∧ x (n + 1) < x n ∧ x n < 4 := by
  sorry

end OMA.S_mse_2195654
