import Mathlib

/-!
# An increasing sequence whose consecutive differences tend to 0 need not converge

The question: if `a₁ ≤ a₂ ≤ ⋯` and `a_{n+1} − a_n → 0`, must `(a_n)` converge? No. The harmonic partial sums `a_n = 1 + 1/2 + ⋯ + 1/n` increase, their differences `1/(n + 1)` tend to `0`, and they tend to `+∞`. Sequences are indexed from `0` here.

Source: https://math.stackexchange.com/questions/3116417
-/

namespace OMA.S_mse_3116417

theorem main : ¬ ∀ a : ℕ → ℝ, Monotone a → Filter.Tendsto (fun n => a (n + 1) - a n) Filter.atTop (nhds 0) → ∃ L : ℝ, Filter.Tendsto a Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_3116417
