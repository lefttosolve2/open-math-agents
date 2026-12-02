import Mathlib

/-!
# If G is an equivalence relation then G composed with G is G

The question asks for a proof that if `G` is an equivalence relation on `A`, then `G ∘ G = G`.
Formalized here: the relational composition of an equivalence relation with itself is itself.

Source: https://math.stackexchange.com/questions/4202728
-/

namespace OMA.S_mse_4202728

theorem main : ∀ (α : Type) (r : α → α → Prop), Equivalence r → Relation.Comp r r = r := by
  sorry

end OMA.S_mse_4202728
