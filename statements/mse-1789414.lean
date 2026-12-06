import Mathlib

/-!
# x + cos x + eˣ = 0 has exactly one real root

The question: prove that `x + cos(x) + eˣ = 0` has exactly one root. The left side is `≤ 0` at `x = −2` and `2` at `x = 0`, so it has a root by the intermediate value theorem; its derivative `1 − sin x + eˣ` is positive, so it is strictly increasing and the root is unique.

Source: https://math.stackexchange.com/questions/1789414
-/

namespace OMA.S_mse_1789414

theorem main : ∃! x : ℝ, x + Real.cos x + Real.exp x = 0 := by
  sorry

end OMA.S_mse_1789414
