import Mathlib

/-!
# sin((2nπ + 1/(2nπ))·sin(2nπ + 1/(2nπ))) → sin 1

The question (NBHM 2013): evaluate `lim_{n→∞} sin((2nπ + 1/(2nπ)) · sin(2nπ + 1/(2nπ)))`. The limit is `sin 1`, over natural `n`. With `X = 2nπ` and `e = 1/X`, `sin(X + e) = sin e`, and `e − e³/6 < sin e ≤ e` gives `|(X + e) sin e − 1| ≤ e`, so the inner factor tends to `1`.

Source: https://math.stackexchange.com/questions/606559
-/

namespace OMA.S_mse_606559

theorem main : Filter.Tendsto (fun n : ℕ => Real.sin ((2 * n * Real.pi + 1 / (2 * n * Real.pi)) * Real.sin (2 * n * Real.pi + 1 / (2 * n * Real.pi)))) Filter.atTop (nhds (Real.sin 1)) := by
  sorry

end OMA.S_mse_606559
