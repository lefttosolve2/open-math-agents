import Mathlib

/-!
# Every rational is the limit of a sequence of irrationals

The question: for every rational number, is there a sequence of irrational numbers converging to it? Yes: `q + √2/(n + 1)` is irrational for every `n` and tends to `q`.

Source: https://math.stackexchange.com/questions/708373
-/

namespace OMA.S_mse_708373

theorem main : ∀ q : ℚ, ∃ x : ℕ → ℝ, (∀ n, Irrational (x n)) ∧ Filter.Tendsto x Filter.atTop (nhds (q : ℝ)) := by
  sorry

end OMA.S_mse_708373
