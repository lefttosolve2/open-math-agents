import Mathlib

/-!
# Σ 5ᵏ/(3ᵏ + 4ᵏ) and Σ tan(1/n) both diverge

The question asks about two series: `Σ_{k≥1} 5ᵏ/(3ᵏ + 4ᵏ)` and `Σ_{n≥1} tan(1/n)`. Both diverge: the first has terms `≥ 1/2` (as `3ᵏ, 4ᵏ ≤ 5ᵏ`), so they do not tend to `0`; the second has terms `tan(1/n) ≥ 1/n`. Both are indexed from `0` here; those extra terms (`1/2` and `tan 0 = 0`) do not affect divergence.

Source: https://math.stackexchange.com/questions/346353
-/

namespace OMA.S_mse_346353

theorem main : ¬ Summable (fun k : ℕ => (5 : ℝ) ^ k / ((3 : ℝ) ^ k + (4 : ℝ) ^ k)) ∧ ¬ Summable (fun n : ℕ => Real.tan (1 / (n : ℝ))) := by
  sorry

end OMA.S_mse_346353
