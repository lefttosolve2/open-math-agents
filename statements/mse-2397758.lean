import Mathlib

/-!
# If xₙ ≠ 0 and xₙ₊₁/xₙ → ℓ with |ℓ| < 1, then xₙ → 0

The question: `(xₙ)` is a real sequence with `xₙ ≠ 0` and `lim xₙ₊₁/xₙ = ℓ`; show `|ℓ| < 1` implies `lim xₙ = 0`. The ratios `|xₙ₊₁|/|xₙ|` tend to `|ℓ| < 1`, so `∑ xₙ` converges by the ratio test and its terms tend to `0`.

Source: https://math.stackexchange.com/questions/2397758
-/

namespace OMA.S_mse_2397758

theorem main : ∀ (x : ℕ → ℝ) (l : ℝ), (∀ n, x n ≠ 0) → Filter.Tendsto (fun n => x (n + 1) / x n) Filter.atTop (nhds l) → |l| < 1 → Filter.Tendsto x Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2397758
