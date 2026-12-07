import Mathlib

/-!
# x − ⌊x⌋ is periodic with minimal period 1

The question: prove that `f(x) = x − ⌊x⌋` is periodic and find its minimal period. The minimal period is `1`: `⌊x + 1⌋ = ⌊x⌋ + 1` gives period `1`; and if `0 < p < 1` were a period, then `f(p) = f(0) = 0`, but `⌊p⌋ = 0` gives `f(p) = p ≠ 0`.

Source: https://math.stackexchange.com/questions/2833941
-/

namespace OMA.S_mse_2833941

theorem main : Function.Periodic (fun x : ℝ => x - ⌊x⌋) 1 ∧ ∀ p : ℝ, 0 < p → Function.Periodic (fun x : ℝ => x - ⌊x⌋) p → 1 ≤ p := by
  sorry

end OMA.S_mse_2833941
