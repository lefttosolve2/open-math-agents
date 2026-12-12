import Mathlib

/-!
# (a+b)/(a+b−c), (b+c)/(b+c−a), (c+a)/(c+a−b) are not all in (1, 2)

The question: for positive reals `a, b, c`, prove that `(a+b)/(a+b−c)`, `(b+c)/(b+c−a)` and `(c+a)/(c+a−b)` do not all lie in the interval `(1, 2)`. A fraction `p/q` with `p > 0` in `(1, 2)` forces `q > 0` and `p < 2q`, which gives `2c < a+b`, `2a < b+c`, `2b < c+a`; adding them is a contradiction.

Source: https://math.stackexchange.com/questions/1870663
-/

namespace OMA.S_mse_1870663

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → ¬ ((a + b) / (a + b - c) ∈ Set.Ioo (1 : ℝ) 2 ∧ (b + c) / (b + c - a) ∈ Set.Ioo (1 : ℝ) 2 ∧ (c + a) / (c + a - b) ∈ Set.Ioo (1 : ℝ) 2) := by
  sorry

end OMA.S_mse_1870663
