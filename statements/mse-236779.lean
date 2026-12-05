import Mathlib

/-!
# |a+b-c| + |a+c-b| + |b+c-a| >= |a| + |b| + |c|

The question asks to show that for all real `α, β, γ`, `|α+β-γ| + |α+γ-β| + |β+γ-α| ≥ |α| + |β| + |γ|`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/236779
-/

namespace OMA.S_mse_236779

theorem main : ∀ α β γ : ℝ, |α| + |β| + |γ| ≤ |α + β - γ| + |α + γ - β| + |β + γ - α| := by
  sorry

end OMA.S_mse_236779
