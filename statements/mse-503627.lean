import Mathlib

/-!
# abc = cba in an abelian group

The question asks whether `abc = cba` in an abelian group, and for a proof if so.
Formalized here: in a commutative group, `a * b * c = c * b * a` for all `a, b, c`.

Source: https://math.stackexchange.com/questions/503627
-/

namespace OMA.S_mse_503627

theorem main : ∀ (G : Type) [CommGroup G] (a b c : G), a * b * c = c * b * a := by
  sorry

end OMA.S_mse_503627
