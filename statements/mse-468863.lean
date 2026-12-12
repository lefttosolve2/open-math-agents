import Mathlib

/-!
# A group in which aba = bab for all a, b is trivial

The question asks for a proof that a group `G` with `aba = bab` for all `a, b` has `|G| = 1`.
Formalized here: every element of such a group equals `1`.

Source: https://math.stackexchange.com/questions/468863
-/

namespace OMA.S_mse_468863

theorem main : ∀ (G : Type) [Group G], (∀ a b : G, a * b * a = b * a * b) → ∀ a : G, a = 1 := by
  sorry

end OMA.S_mse_468863
