import Mathlib

/-!
# Between two roots of 1 − eˣ sin x lies a root of 1 + eˣ cos x

The question: with `f(x) = 1 − eˣ sin x` and `g(x) = 1 + eˣ cos x`, prove that between any two roots of `f` there is at least one root of `g`. `h(x) = e^{−x} − sin x` has the same roots as `f`; by Rolle `h′(c) = −e^{−c} − cos c = 0` for some `c` strictly between, and multiplying by `−e^c` gives `g(c) = 0`.

Source: https://math.stackexchange.com/questions/1785107
-/

namespace OMA.S_mse_1785107

theorem main : ∀ a b : ℝ, a < b → 1 - Real.exp a * Real.sin a = 0 → 1 - Real.exp b * Real.sin b = 0 → ∃ c ∈ Set.Ioo a b, 1 + Real.exp c * Real.cos c = 0 := by
  sorry

end OMA.S_mse_1785107
