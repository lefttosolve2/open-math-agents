import Mathlib

/-!
# The limit of a_n = (a_{n-1} + a_{n-2})/2

The question asks about the sequence `a_n = (a_{n-1} + a_{n-2})/2`.
Formalized here: with `a_{n+2} = (a_{n+1} + a_n)/2`, the sequence converges to `(a_0 + 2 a_1)/3`.

Source: https://math.stackexchange.com/questions/1330605
-/

namespace OMA.S_mse_1330605

theorem main : ∀ a : ℕ → ℝ, (∀ n, a (n + 2) = (a (n + 1) + a n) / 2) → Filter.Tendsto a Filter.atTop (nhds ((a 0 + 2 * a 1) / 3)) := by
  sorry

end OMA.S_mse_1330605
