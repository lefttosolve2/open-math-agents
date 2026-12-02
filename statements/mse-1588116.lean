import Mathlib

/-!
# f(a,c,b,d) > f(a,b,c,d) > f(a,b,d,c) for a < b < c < d

The question defines `f(a,b,c,d) = (a-b)^2 + (b-c)^2 + (c-d)^2 + (d-a)^2` and asks for a proof that `f(a,c,b,d) > f(a,b,c,d) > f(a,b,d,c)` when `a < b < c < d`.
Formalized here: for any `f` satisfying that formula and real `a < b < c < d`, both inequalities hold.

Source: https://math.stackexchange.com/questions/1588116
-/

namespace OMA.S_mse_1588116

theorem main : ∀ f : ℝ → ℝ → ℝ → ℝ → ℝ, (∀ a b c d, f a b c d = (a - b) ^ 2 + (b - c) ^ 2 + (c - d) ^ 2 + (d - a) ^ 2) → ∀ a b c d : ℝ, a < b → b < c → c < d → f a c b d > f a b c d ∧ f a b c d > f a b d c := by
  sorry

end OMA.S_mse_1588116
