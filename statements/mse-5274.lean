import Mathlib

/-!
# Every f : ℝ → ℝ is uniquely an even function plus an odd function

The question: how does one split a function `ℝ → ℝ` into its even and odd parts, as in the proof that every such function is the sum of an even and an odd function? Stated with uniqueness: there is exactly one pair `(g, h)` with `g` even, `h` odd and `f = g + h`, namely `g(x) = (f(x) + f(−x))/2` and `h(x) = (f(x) − f(−x))/2`.

Source: https://math.stackexchange.com/questions/5274
-/

namespace OMA.S_mse_5274

theorem main : ∀ f : ℝ → ℝ, ∃! p : (ℝ → ℝ) × (ℝ → ℝ), (∀ x, p.1 (-x) = p.1 x) ∧ (∀ x, p.2 (-x) = -p.2 x) ∧ ∀ x, f x = p.1 x + p.2 x := by
  sorry

end OMA.S_mse_5274
