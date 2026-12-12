import Mathlib

/-!
# t_1 = 20, t_2 = 21, t_n = (5t_{n-1} + 1)/(25t_{n-2}): t_2020 = 101/525

The question defines `t_1 = 20`, `t_2 = 21` and `t_n = (5t_{n-1} + 1)/(25t_{n-2})` for `n ≥ 3`, and asks for `p + q` where `t_{2020} = p/q` in lowest terms.
Formalized here for a real sequence: `t_{2020} = 101/525` (so `p + q = 626`, as `101` and `525` are coprime).

Source: https://math.stackexchange.com/questions/3736729
-/

namespace OMA.S_mse_3736729

theorem main : ∀ t : ℕ → ℝ, t 1 = 20 → t 2 = 21 → (∀ n ≥ 3, t n = (5 * t (n - 1) + 1) / (25 * t (n - 2))) → t 2020 = 101 / 525 := by
  sorry

end OMA.S_mse_3736729
