import Mathlib

/-!
# A finite set of real numbers is compact

The question asks for a proof that any finite set of points in `ℝ` is compact.
Formalized here: every finite `s : Set ℝ` is compact.

Source: https://math.stackexchange.com/questions/1457547
-/

namespace OMA.S_mse_1457547

theorem main : ∀ s : Set ℝ, s.Finite → IsCompact s := by
  sorry

end OMA.S_mse_1457547
