import Mathlib

/-!
# A propositional tautology with nested implications

The question asks for a proof that `(A → (B → C)) → ((A → (C → D)) → (A → (B → D)))` is a tautology.
Formalized here: that implication for propositions.

Source: https://math.stackexchange.com/questions/1251779
-/

namespace OMA.S_mse_1251779

theorem main : ∀ A B C D : Prop, (A → (B → C)) → ((A → (C → D)) → (A → (B → D))) := by
  sorry

end OMA.S_mse_1251779
