import Mathlib

/-!
# (ln n)^(1/n) → 1

The question: find the limit of `(ln n)^(1/n)`. The limit is `1`: for `n ≥ 3`, `1 ≤ ln n ≤ n`, so `1 ≤ (ln n)^(1/n) ≤ n^(1/n) → 1`. The power is the real power `rpow`.

Source: https://math.stackexchange.com/questions/2573754
-/

namespace OMA.S_mse_2573754

theorem main : Filter.Tendsto (fun n : ℕ => Real.log n ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_2573754
