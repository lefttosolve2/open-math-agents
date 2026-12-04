import Mathlib

/-!
# x_1 = 1, x_{n+1} = 1/(2 + x_n) converges to sqrt 2 - 1

The question defines `x_1 = 1`, `x_{n+1} = 1/(2 + x_n)` and asks to show the sequence converges and to evaluate its limit.
Formalized here: such a real sequence (indexed from `1`) tends to `√2 - 1`.

Source: https://math.stackexchange.com/questions/3923914
-/

namespace OMA.S_mse_3923914

theorem main : ∀ x : ℕ → ℝ, x 1 = 1 → (∀ n : ℕ, 1 ≤ n → x (n + 1) = 1 / (2 + x n)) → Filter.Tendsto x Filter.atTop (nhds (Real.sqrt 2 - 1)) := by
  sorry

end OMA.S_mse_3923914
