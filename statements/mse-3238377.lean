import Mathlib

/-!
# ∑_{n≥1} x e^{-nx} = x / (e^x - 1)

The question asks to prove `∑_{n=1}^∞ x e^{-nx} = x/(e^x - 1)` for `x ∈ [0, 1]`.
Formalized for `0 < x ≤ 1`: at `x = 0` the right side `x/(e^x - 1)` is undefined (the left side is `0`), so that endpoint is left out. The sum is written over `n ∈ ℕ` with exponent `n + 1`.

Source: https://math.stackexchange.com/questions/3238377
-/

namespace OMA.S_mse_3238377

theorem main : ∀ x : ℝ, 0 < x → x ≤ 1 → ∑' n : ℕ, x * Real.exp (-((n : ℝ) + 1) * x) = x / (Real.exp x - 1) := by
  sorry

end OMA.S_mse_3238377
