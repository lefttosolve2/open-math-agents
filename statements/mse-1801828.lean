import Mathlib

/-!
# If bₙ → L > 0, then Σ bₙ/n diverges

The question: if `aₙ = bₙ/n` for `n ≥ 1` and `bₙ → L > 0`, prove `Σ aₙ` diverges. Stated as non-summability over `ℕ` (the `n = 0` term is `bₙ/0 = 0` in Lean and does not matter). Eventually `bₙ > L/2`, so `aₙ ≥ (L/2)/n`, and the harmonic series diverges.

Source: https://math.stackexchange.com/questions/1801828
-/

namespace OMA.S_mse_1801828

theorem main : ∀ (b : ℕ → ℝ) (L : ℝ), 0 < L → Filter.Tendsto b Filter.atTop (nhds L) → ¬ Summable (fun n : ℕ => b n / n) := by
  sorry

end OMA.S_mse_1801828
