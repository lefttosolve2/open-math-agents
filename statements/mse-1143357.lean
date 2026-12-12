import Mathlib

/-!
# A subset of more than half a finite group generates it

The question takes a subset `S` of a finite group `G` with `2|S| > |G|` and asks to show that `S` generates `G`.
Formalized here with `Nat.card`: the subgroup closure of `S` is all of `G`.

Source: https://math.stackexchange.com/questions/1143357
-/

namespace OMA.S_mse_1143357

theorem main : ∀ (G : Type) [Group G] [Finite G] (S : Set G), Nat.card G < 2 * Nat.card S → Subgroup.closure S = ⊤ := by
  sorry

end OMA.S_mse_1143357
