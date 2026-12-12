import Mathlib

/-!
# A surjection A → B gives a bijection from a subset of A onto B

The question asks to prove that if `f : A → B` is surjective, then there are a subset `C ⊆ A` and a bijection `φ : C → B`.
Formalized here for types `A`, `B`.

Source: https://math.stackexchange.com/questions/3885667
-/

namespace OMA.S_mse_3885667

theorem main : ∀ (A B : Type) (f : A → B), Function.Surjective f → ∃ (C : Set A) (φ : C → B), Function.Bijective φ := by
  sorry

end OMA.S_mse_3885667
