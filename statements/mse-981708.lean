import Mathlib

/-!
# floor(x) - x does not tend to 0 as x tends to infinity

The question asks whether `lim_{x → ∞} (⌊x⌋ - x) = 0`.
Formalized here as the answer "no": `⌊x⌋ - x` does not tend to `0` as `x → +∞` in `ℝ` (it equals `-1/2` along `x = n + 1/2`).

Source: https://math.stackexchange.com/questions/981708
-/

namespace OMA.S_mse_981708

theorem main : ¬ Filter.Tendsto (fun x : ℝ => (⌊x⌋ : ℝ) - x) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_981708
