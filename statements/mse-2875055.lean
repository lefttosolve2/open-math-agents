import Mathlib

/-!
# v(b - v)/(v + 1) ≥ (b - 1)/2 for naturals 1 ≤ v < b/2

The question asks to prove `v(b - v)/(v + 1) ≥ (b - 1)/2` for natural numbers `v, b` with `1 ≤ v < b/2`.
Formalized here over `ℝ` for natural `v, b`.

Source: https://math.stackexchange.com/questions/2875055
-/

namespace OMA.S_mse_2875055

theorem main : ∀ v b : ℕ, 1 ≤ v → (v : ℝ) < (b : ℝ) / 2 → ((b : ℝ) - 1) / 2 ≤ (v : ℝ) * ((b : ℝ) - v) / ((v : ℝ) + 1) := by
  sorry

end OMA.S_mse_2875055
