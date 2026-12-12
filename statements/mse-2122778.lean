import Mathlib

/-!
# If aₙ > 0 and Σaₙ converges, then liminf n·aₙ = 0

The question: for a positive sequence with `Σ aₙ` convergent, prove `liminf n·aₙ = 0`. Since `n·aₙ > 0`, the liminf is `≥ 0`, so `liminf = 0` says exactly that `n·aₙ < ε` for infinitely many `n`, for every `ε > 0`; that is the form stated here. If instead `n·aₙ ≥ ε` for all large `n`, then `aₙ ≥ ε/n` and `Σ aₙ` would diverge with the harmonic series.

Source: https://math.stackexchange.com/questions/2122778
-/

namespace OMA.S_mse_2122778

theorem main : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Summable a → ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) * a n < ε := by
  sorry

end OMA.S_mse_2122778
