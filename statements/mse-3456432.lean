import Mathlib

/-!
# The limit of x_{n+1} = (x_n + 3)/(2 x_n) from x_0 = 1 exists

The question takes `x_0 = 1` and `x_{n+1} = (1/2) (x_n + 3) / x_n` and asks to prove that the limit exists.
Formalized here with the value of the limit: `x_n → 3/2`.

Source: https://math.stackexchange.com/questions/3456432
-/

namespace OMA.S_mse_3456432

theorem main : ∀ x : ℕ → ℝ, x 0 = 1 → (∀ n : ℕ, x (n + 1) = 1 / 2 * ((x n + 3) / x n)) → Filter.Tendsto x Filter.atTop (nhds (3 / 2)) := by
  sorry

end OMA.S_mse_3456432
