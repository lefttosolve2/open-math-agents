import Mathlib

/-!
# Bounded partial sums give a bounded sequence of terms

The question: if the partial sums `Aₙ` of `∑ aₙ` are bounded, then `(aₙ)` is bounded. Indexed from `0`, with `Aₙ = ∑_{k<n} aₖ`. Since `aₙ = Aₙ₊₁ − Aₙ`, `|Aₙ| ≤ M` for all `n` gives `|aₙ| ≤ 2M`.

Source: https://math.stackexchange.com/questions/2272307
-/

namespace OMA.S_mse_2272307

theorem main : ∀ a : ℕ → ℝ, (∃ M, ∀ n, |∑ k ∈ Finset.range n, a k| ≤ M) → ∃ M, ∀ n, |a n| ≤ M := by
  sorry

end OMA.S_mse_2272307
