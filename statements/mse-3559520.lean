import Mathlib

/-!
# A surjective image of a finite set is finite

The question asks to show that if `f : X → Y` is surjective and `X` is finite then `Y` is finite.
Formalized here: for `f : X → Y` surjective with `X` finite, `Y` is finite.

Source: https://math.stackexchange.com/questions/3559520
-/

namespace OMA.S_mse_3559520

theorem main : ∀ (X Y : Type) (f : X → Y), Finite X → Function.Surjective f → Finite Y := by
  sorry

end OMA.S_mse_3559520
