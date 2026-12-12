import Mathlib

/-!
# xₙ → L implies |xₙ| → |L|, the converse fails, and xₙ → 0 iff |xₙ| → 0

The question: show (i) `xₙ → 0` iff `|xₙ| → 0`; (ii) `xₙ → L` implies `|xₙ| → |L|`; is the converse of (ii) true? It is not: `xₙ = (−1)ⁿ` has `|xₙ| → 1 = |1|`, but its odd terms are all `−1`, so `xₙ` does not tend to `1`. (ii) is `||xₙ| − |L|| ≤ |xₙ − L|`; (i) backwards squeezes `|xₙ|`.

Source: https://math.stackexchange.com/questions/667084
-/

namespace OMA.S_mse_667084

theorem main : (∀ x : ℕ → ℝ, Filter.Tendsto x Filter.atTop (nhds 0) ↔ Filter.Tendsto (fun n => |x n|) Filter.atTop (nhds 0)) ∧ (∀ (x : ℕ → ℝ) (L : ℝ), Filter.Tendsto x Filter.atTop (nhds L) → Filter.Tendsto (fun n => |x n|) Filter.atTop (nhds |L|)) ∧ ¬ (∀ (x : ℕ → ℝ) (L : ℝ), Filter.Tendsto (fun n => |x n|) Filter.atTop (nhds |L|) → Filter.Tendsto x Filter.atTop (nhds L)) := by
  sorry

end OMA.S_mse_667084
