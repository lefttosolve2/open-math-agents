import Mathlib

/-!
# (2ˣ + 3ˣ + 5ˣ + 7ˣ + 11ˣ + 13ˣ)^(1/x) → 13 as x → ∞

The question: find `lim_{x→∞} (2ˣ + 3ˣ + 5ˣ + 7ˣ + 11ˣ + 13ˣ)^(1/x)`. The limit is `13`: for `x > 0` the sum lies between `13ˣ` and `6·13ˣ`, so its `1/x`-th power lies between `13` and `6^(1/x)·13 → 13`.

Source: https://math.stackexchange.com/questions/112698
-/

namespace OMA.S_mse_112698

theorem main : Filter.Tendsto (fun x : ℝ => ((2 : ℝ) ^ x + (3 : ℝ) ^ x + (5 : ℝ) ^ x + (7 : ℝ) ^ x + (11 : ℝ) ^ x + (13 : ℝ) ^ x) ^ (1 / x)) Filter.atTop (nhds 13) := by
  sorry

end OMA.S_mse_112698
