import Mathlib

/-!
# The sum of the sums of the sums of the first n naturals is n(n + 1)(n + 2)(n + 3)/24; z₂₀ = 8855

The question: with `xₙ = 1 + 2 + ⋯ + n`, `yₙ = x₁ + ⋯ + xₙ`, `zₙ = y₁ + ⋯ + yₙ`, find `z₂₀` (and a closed form). Stated as `24 zₙ = n(n + 1)(n + 2)(n + 3)` for all `n` together with `z₂₀ = 8855`; the sums run from `0`, which adds only zero terms. By induction `2xₙ = n(n + 1)` and `6yₙ = n(n + 1)(n + 2)`.

Source: https://math.stackexchange.com/questions/234304
-/

namespace OMA.S_mse_234304

theorem main : (∀ n : ℕ, 24 * ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1), i = n * (n + 1) * (n + 2) * (n + 3)) ∧ ∑ k ∈ Finset.range 21, ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1), i = 8855 := by
  sorry

end OMA.S_mse_234304
