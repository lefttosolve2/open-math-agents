import Mathlib

/-!
# If aₙ → 0, then ∑ (aₙ − aₙ₊₁) = a₀

The question: if `aₙ → 0`, show `∑_{n=0}^{∞} (aₙ − aₙ₊₁) = a₀`. The sum is read as the limit of partial sums. The `N`-th partial sum telescopes to `a₀ − a_N`, which tends to `a₀`.

Source: https://math.stackexchange.com/questions/2012865
-/

namespace OMA.S_mse_2012865

theorem main : ∀ a : ℕ → ℝ, Filter.Tendsto a Filter.atTop (nhds 0) → Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, (a n - a (n + 1))) Filter.atTop (nhds (a 0)) := by
  sorry

end OMA.S_mse_2012865
