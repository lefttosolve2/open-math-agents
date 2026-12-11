import Mathlib

/-!
# If aₙ > 0 and ∑ aₙ diverges, then ∑ aₙ/(aₙ + 1) diverges

The question: let `aₙ > 0` with partial sums `Sₙ → ∞`; prove that `∑ aₖ/(aₖ + 1)` diverges. The sequence is indexed from `0` here. If `∑ aₖ/(aₖ + 1)` converged, its terms would eventually be below `1/2`, which forces `aₖ < 1` and then `aₖ ≤ 2·aₖ/(aₖ + 1)`; so `∑ aₖ` would converge, against `Sₙ → ∞`.

Source: https://math.stackexchange.com/questions/2175678
-/

namespace OMA.S_mse_2175678

theorem main : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, a k) Filter.atTop Filter.atTop → ¬ Summable (fun n => a n / (a n + 1)) := by
  sorry

end OMA.S_mse_2175678
