import Mathlib

/-!
# floor(floor(x/2)/2) = floor(x/4)

The question asks to prove `⌊⌊x/2⌋/2⌋ = ⌊x/4⌋`. Formalized for every real number `x`.

Source: https://math.stackexchange.com/questions/433293
-/

namespace OMA.S_mse_433293

theorem main : ∀ x : ℝ, ⌊((⌊x / 2⌋ : ℤ) : ℝ) / 2⌋ = ⌊x / 4⌋ := by
  sorry

end OMA.S_mse_433293
