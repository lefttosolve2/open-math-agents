import Mathlib

/-!
# If xₙ ≤ yₙ for infinitely many n, then lim xₙ ≤ lim yₙ

The question: if `(xₙ)` and `(yₙ)` converge and infinitely many terms satisfy `xₙ ≤ yₙ`, prove `lim xₙ ≤ lim yₙ`. The difference `yₙ − xₙ` converges to `b − a` and lies in the closed set `[0, ∞)` for infinitely many `n`, so the limit lies there too.

Source: https://math.stackexchange.com/questions/2244972
-/

namespace OMA.S_mse_2244972

theorem main : ∀ (x y : ℕ → ℝ) (a b : ℝ), Filter.Tendsto x Filter.atTop (nhds a) → Filter.Tendsto y Filter.atTop (nhds b) → {n | x n ≤ y n}.Infinite → a ≤ b := by
  sorry

end OMA.S_mse_2244972
