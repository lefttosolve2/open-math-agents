import Mathlib

/-!
# 1/(2ˣ − 5ˣ + 3ˣ) → 0 as x → ∞

The question: evaluate `lim_{x→∞} 1/(2ˣ − 5ˣ + 3ˣ)`. The limit is `0`: once `(3/5)ˣ < 1/4` (and `x ≥ 0`, so `2ˣ ≤ 3ˣ`), the denominator is at most `−5ˣ/2`, so `−2/5ˣ ≤ 1/(2ˣ − 5ˣ + 3ˣ) ≤ 0`. The powers are real powers (`rpow`).

Source: https://math.stackexchange.com/questions/2397782
-/

namespace OMA.S_mse_2397782

theorem main : Filter.Tendsto (fun x : ℝ => 1 / ((2 : ℝ) ^ x - (5 : ℝ) ^ x + (3 : ℝ) ^ x)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2397782
