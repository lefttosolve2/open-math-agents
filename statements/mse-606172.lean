import Mathlib

/-!
# If 2xₙ₊₁ − xₙ → x, then xₙ → x

The question: if `lim (2xₙ₊₁ − xₙ) = x` for a real sequence, is `lim xₙ = x`? Yes. With `yₙ = xₙ − x`, `yₙ₊₁ = (yₙ + eₙ)/2` where `eₙ = 2xₙ₊₁ − xₙ − x → 0`; once `|eₙ| < ε/2`, induction gives `|y_{N+k}| ≤ |y_N|/2ᵏ + ε/2`.

Source: https://math.stackexchange.com/questions/606172
-/

namespace OMA.S_mse_606172

theorem main : ∀ (u : ℕ → ℝ) (x : ℝ), Filter.Tendsto (fun n => 2 * u (n + 1) - u n) Filter.atTop (nhds x) → Filter.Tendsto u Filter.atTop (nhds x) := by
  sorry

end OMA.S_mse_606172
