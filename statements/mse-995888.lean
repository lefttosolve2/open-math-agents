import Mathlib

/-!
# If xₙ → ±∞ and xₙyₙ converges, then yₙ → 0

The question: if `xₙ → +∞` or `xₙ → −∞` and `xₙyₙ` converges, prove that `yₙ → 0`. Real sequences. Eventually `xₙ ≠ 0` and `1/xₙ → 0`, so `yₙ = (xₙyₙ)·(1/xₙ) → L·0 = 0`.

Source: https://math.stackexchange.com/questions/995888
-/

namespace OMA.S_mse_995888

theorem main : ∀ (x y : ℕ → ℝ) (L : ℝ), (Filter.Tendsto x Filter.atTop Filter.atTop ∨ Filter.Tendsto x Filter.atTop Filter.atBot) → Filter.Tendsto (fun n => x n * y n) Filter.atTop (nhds L) → Filter.Tendsto y Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_995888
