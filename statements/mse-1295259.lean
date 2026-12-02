import Mathlib

/-!
# a^|G| = e in a finite group

The question asks how to prove `a^|G| = e` for `a` in a finite group `G` with identity `e`.
Formalized here: for a finite group `G` and `a : G`, `a ^ Fintype.card G = 1`.

Source: https://math.stackexchange.com/questions/1295259
-/

namespace OMA.S_mse_1295259

theorem main : ∀ (G : Type) [Group G] [Fintype G] (a : G), a ^ Fintype.card G = 1 := by
  sorry

end OMA.S_mse_1295259
