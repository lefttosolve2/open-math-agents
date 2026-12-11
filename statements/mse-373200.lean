import Mathlib

/-!
# If S ∘ R ⊆ R ∘ S for transitive R and S, then R ∘ S is transitive

The question: suppose `R` and `S` are transitive relations on `A`. Prove that if `S ∘ R ⊆ R ∘ S` then `R ∘ S` is transitive. Composition is read as in the question (apply the right factor first): `x (R ∘ S) z` means `∃ y, x S y ∧ y R z`, and `x (S ∘ R) z` means `∃ y, x R y ∧ y S z`.

Source: https://math.stackexchange.com/questions/373200
-/

namespace OMA.S_mse_373200

theorem main : ∀ (A : Type*) (R S : A → A → Prop), (∀ x y z, R x y → R y z → R x z) → (∀ x y z, S x y → S y z → S x z) → (∀ x z, (∃ y, R x y ∧ S y z) → ∃ y, S x y ∧ R y z) → ∀ x y z, (∃ w, S x w ∧ R w y) → (∃ w, S y w ∧ R w z) → ∃ w, S x w ∧ R w z := by
  sorry

end OMA.S_mse_373200
