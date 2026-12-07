import Mathlib

/-!
# A sequence with infinitely many zeros cannot converge to a non-zero number

The question: show that there is no sequence with infinitely many zeros that converges to a non-zero number. "Infinitely many zeros" is written as: for every `N` there is `n ≥ N` with `aₙ = 0`; the conclusion is that any limit is `0`. If `aₙ → L ≠ 0`, then `aₙ ≠ 0` for all large `n`.

Source: https://math.stackexchange.com/questions/4839467
-/

namespace OMA.S_mse_4839467

theorem main : ∀ (a : ℕ → ℝ) (L : ℝ), (∀ N : ℕ, ∃ n ≥ N, a n = 0) → Filter.Tendsto a Filter.atTop (nhds L) → L = 0 := by
  sorry

end OMA.S_mse_4839467
