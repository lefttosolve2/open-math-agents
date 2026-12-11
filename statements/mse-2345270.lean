import Mathlib

/-!
# If f is continuous and |f(x)| → 1 as x → ∞, then f(x) → 1 or f(x) → −1

The question: let `f : ℝ → ℝ` be continuous with `lim_{x→∞} |f(x)| = 1`; prove `lim_{x→∞} f(x) = 1` or `lim_{x→∞} f(x) = −1`. Eventually `|f| > 1/2`, so `f` has no zero on `[N, ∞)`; by the intermediate value theorem it keeps the sign of `f(N)` there, and then `f = |f|` or `f = −|f|` on `[N, ∞)`.

Source: https://math.stackexchange.com/questions/2345270
-/

namespace OMA.S_mse_2345270

theorem main : ∀ f : ℝ → ℝ, Continuous f → Filter.Tendsto (fun x => |f x|) Filter.atTop (nhds 1) → Filter.Tendsto f Filter.atTop (nhds 1) ∨ Filter.Tendsto f Filter.atTop (nhds (-1)) := by
  sorry

end OMA.S_mse_2345270
