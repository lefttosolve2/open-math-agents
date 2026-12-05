import Mathlib

/-!
# K and gKg^-1 have the same cardinality

The question asks how to show that `K` and `gKg⁻¹` have the same cardinality for a subset `K` of a group `G`.
Formalized here: the image of `K` under conjugation by `g` has the same `Nat.card` as `K`.

Source: https://math.stackexchange.com/questions/511902
-/

namespace OMA.S_mse_511902

theorem main : ∀ (G : Type) [Group G] (K : Set G) (g : G), Nat.card ((fun x => g * x * g⁻¹) '' K) = Nat.card K := by
  sorry

end OMA.S_mse_511902
