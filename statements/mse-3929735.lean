import Mathlib

/-!
# 1 - ab ≥ (1 - a)(1 - b) for a, b in [0, 1]

The question asks whether `1 - ab ≥ (1-a)(1-b)` holds for `a, b ∈ [0, 1]`. It does.
Formalized here: as stated.

Source: https://math.stackexchange.com/questions/3929735
-/

namespace OMA.S_mse_3929735

theorem main : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → (1 - a) * (1 - b) ≤ 1 - a * b := by
  sorry

end OMA.S_mse_3929735
