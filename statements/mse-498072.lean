import Mathlib

/-!
# |A| ≤ |B| and |B| ≤ |C| imply |A| ≤ |C|

The question asks: to show that `|A| ≤ |B|` and `|B| ≤ |C|` give `|A| ≤ |C|`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/498072
-/

namespace OMA.S_mse_498072

theorem main : ∀ (α β γ : Type) (A : Set α) (B : Set β) (C : Set γ), Cardinal.mk A ≤ Cardinal.mk B → Cardinal.mk B ≤ Cardinal.mk C → Cardinal.mk A ≤ Cardinal.mk C := by
  sorry

end OMA.S_mse_498072
