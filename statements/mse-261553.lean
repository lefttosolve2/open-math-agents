import Mathlib

/-!
# ⌊x + a⌋ = ⌊x + b⌋ for all real x implies a = b

The question: show that if `⌊x + a⌋ = ⌊x + b⌋` for all `x ∈ ℝ` then `a = b`. Taking `x = −a` and `x = −b` gives `0 ≤ b − a` and `0 ≤ a − b`.

Source: https://math.stackexchange.com/questions/261553
-/

namespace OMA.S_mse_261553

theorem main : ∀ a b : ℝ, (∀ x : ℝ, ⌊x + a⌋ = ⌊x + b⌋) → a = b := by
  sorry

end OMA.S_mse_261553
