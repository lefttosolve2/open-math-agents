import Mathlib

/-!
# x/(x + sin x) → 1 as x → ∞, while 1/(1 + cos x) has no limit

The question: `lim_{x→∞} x/(x + sin x)` is of type `∞/∞`, but l'Hôpital gives `lim 1/(1 + cos x)`, which does not exist, while the original limit is clearly `1`; where is the mistake? The statement records both facts: `x/(x + sin x) → 1`, and `1/(1 + cos x)` has no limit as `x → ∞` (it equals `1/2` at `x = 2πn` and `1` at `x = 2πn + π/2`). L'Hôpital's rule only says something when the ratio of derivatives has a limit.

Source: https://math.stackexchange.com/questions/1710786
-/

namespace OMA.S_mse_1710786

theorem main : Filter.Tendsto (fun x : ℝ => x / (x + Real.sin x)) Filter.atTop (nhds 1) ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x : ℝ => 1 / (1 + Real.cos x)) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_1710786
