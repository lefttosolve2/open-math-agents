import Mathlib

/-!
# If ∑ xₖ² = 1 and ∑ xₖ = 0, then min xⱼ · max xₖ ≤ −1/n

The question: for reals `x₁, …, xₙ` with `∑ xₖ² = 1` and `∑ xₖ = 0`, prove `min xⱼ · max xₖ ≤ −1/n`. Here `m` and `M` are the minimum and maximum (attained values bounding every `xₖ`). Each `(xₖ − m)(xₖ − M) ≤ 0`; summing gives `1 − (m + M)·0 + n·mM ≤ 0`.

Source: https://math.stackexchange.com/questions/1925564
-/

namespace OMA.S_mse_1925564

theorem main : ∀ (n : ℕ) (x : Fin n → ℝ) (m M : ℝ), ∑ k, x k ^ 2 = 1 → ∑ k, x k = 0 → (∃ i, x i = m) → (∀ k, m ≤ x k) → (∃ j, x j = M) → (∀ k, x k ≤ M) → m * M ≤ -1 / n := by
  sorry

end OMA.S_mse_1925564
