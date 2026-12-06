import Mathlib

/-!
# The periods of a function form a subgroup

The question: prove that the set of all periods of a function is a subgroup. Stated for `f : ℝ → ℝ`: the set `{p : f(x + p) = f(x) for all x}` is the carrier of an additive subgroup of `ℝ`. It contains `0`, and if `a, b` are periods then so are `a + b` (`f(x + a + b) = f(x + a) = f(x)`) and `−a` (`f(x − a) = f(x − a + a) = f(x)`).

Source: https://math.stackexchange.com/questions/1168255
-/

namespace OMA.S_mse_1168255

theorem main : ∀ f : ℝ → ℝ, ∃ H : AddSubgroup ℝ, (H : Set ℝ) = {p | ∀ x, f (x + p) = f x} := by
  sorry

end OMA.S_mse_1168255
