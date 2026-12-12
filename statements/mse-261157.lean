import Mathlib

/-!
# S = f^-1(f(S)) for all subsets S iff f is injective

The question asks to show `S ⊆ f^-1(f(S))` for all subsets `S`, and that `S = f^-1(f(S))` for all `S` iff `f` is injective.
Formalized here: both statements for a function `f : A → B`.

Source: https://math.stackexchange.com/questions/261157
-/

namespace OMA.S_mse_261157

theorem main : ∀ (A B : Type) (f : A → B), (∀ S : Set A, S ⊆ f ⁻¹' (f '' S)) ∧ ((∀ S : Set A, S = f ⁻¹' (f '' S)) ↔ Function.Injective f) := by
  sorry

end OMA.S_mse_261157
