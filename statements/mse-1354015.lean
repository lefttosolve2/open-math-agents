import Mathlib

/-!
# The mediant claim for a/b < c/d and e/f < g/h fails

The question asks whether `a/b < c/d` and `e/f < g/h` give `(a+e)/(b+f) < (c+g)/(d+h)`. It does not.
Formalized here: the implication fails for positive denominators, with the counterexample `a/b = 500/1000`, `c/d = 51/100`, `e/f = 0/1`, `g/h = 1/10000`.

Source: https://math.stackexchange.com/questions/1354015
-/

namespace OMA.S_mse_1354015

theorem main : ¬ ∀ a b c d e f g h : ℝ, 0 < b → 0 < d → 0 < f → 0 < h → a / b < c / d → e / f < g / h → (a + e) / (b + f) < (c + g) / (d + h) := by
  sorry

end OMA.S_mse_1354015
