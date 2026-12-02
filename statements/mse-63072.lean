import Mathlib

/-!
# For a finite set, surjective iff injective

The question asks to show that for a finite set `S`, a map `f : S → S` is surjective iff it is injective.
Formalized here for a finite type.

Source: https://math.stackexchange.com/questions/63072
-/

namespace OMA.S_mse_63072

theorem main : ∀ (S : Type) [Finite S] (f : S → S), Function.Surjective f ↔ Function.Injective f := by
  sorry

end OMA.S_mse_63072
