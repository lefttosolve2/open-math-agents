import Mathlib

/-!
# n!/nⁿ → 0

The question: show that `x!/xˣ → 0` as `x → ∞`. The factorial is read on natural numbers `n`. `(m + 1)! ≤ (m + 1)ᵐ` by induction, so `0 ≤ n!/nⁿ ≤ 1/n` for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/320685
-/

namespace OMA.S_mse_320685

theorem main : Filter.Tendsto (fun n : ℕ => (Nat.factorial n : ℝ) / (n : ℝ) ^ n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_320685
