import Mathlib

/-!
# x ~ y iff y = a x b with a in A and b in B is an equivalence relation

The question asks for a proof that, for subgroups `A, B` of a group `G`, the relation `x ∼ y` iff `y = a x b`
for some `a ∈ A`, `b ∈ B` is an equivalence relation.
Formalized here: that relation is an equivalence.

Source: https://math.stackexchange.com/questions/1054659
-/

namespace OMA.S_mse_1054659

theorem main : ∀ (G : Type) [Group G] (A B : Subgroup G),
    Equivalence (fun x y : G => ∃ a ∈ A, ∃ b ∈ B, y = a * x * b) := by
  sorry

end OMA.S_mse_1054659
