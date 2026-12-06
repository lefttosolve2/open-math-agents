import Mathlib

/-!
# The sequence a₁ = √2, aₙ₊₁ = √(1 + √aₙ) converges

The question: with `a₁ = √2` and `aₙ₊₁ = √(1 + √aₙ)`, show that `(aₙ)` converges. Indexed from `0` here. The sequence is bounded above by `4` and increasing (both by induction, using that `√` is monotone), so it converges to its supremum.

Source: https://math.stackexchange.com/questions/1928604
-/

namespace OMA.S_mse_1928604

theorem main : ∀ a : ℕ → ℝ, a 0 = Real.sqrt 2 → (∀ n, a (n + 1) = Real.sqrt (1 + Real.sqrt (a n))) → ∃ L, Filter.Tendsto a Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_1928604
