import Mathlib

/-!
# |A| < |B| <= |C| implies |A| < |C|

The question asks whether `|A| < |B| ≤ |C| ⟹ |A| < |C|` can be proved without constructing functions.
Formalized here: for types `α β γ`, `#α < #β → #β ≤ #γ → #α < #γ`.

Source: https://math.stackexchange.com/questions/1794753
-/

namespace OMA.S_mse_1794753

theorem main : ∀ α β γ : Type, Cardinal.mk α < Cardinal.mk β → Cardinal.mk β ≤ Cardinal.mk γ → Cardinal.mk α < Cardinal.mk γ := by
  sorry

end OMA.S_mse_1794753
