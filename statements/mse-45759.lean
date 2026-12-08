import Mathlib

/-!
# cos(π√(n² − n)) → 0

The question: find `lim_{n→∞} cos(π√(n² − n))` (the asker suspected it does not exist). The limit is `0`, over natural `n`. With `δ = n − 1/2 − √(n² − n)`, `π√(n² − n) = nπ − (πδ + π/2)`, so `|cos(π√(n² − n))| = |sin(πδ)| ≤ πδ`, and `δ(n − 1/2 + √(n² − n)) = 1/4` gives `0 ≤ δ ≤ 1/(2n)` for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/45759
-/

namespace OMA.S_mse_45759

theorem main : Filter.Tendsto (fun n : ℕ => Real.cos (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - n))) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_45759
