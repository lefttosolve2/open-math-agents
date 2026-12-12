import Mathlib

/-!
# (a, b) R (c, d) iff ad = bc is an equivalence relation on pairs with b nonzero

The question asks for a proof that `(a, b) R (c, d) ⇔ ad = bc` is an equivalence relation.
Formalized here: on pairs of integers whose second component is nonzero.

Source: https://math.stackexchange.com/questions/611902
-/

namespace OMA.S_mse_611902

theorem main : Equivalence (fun x y : {p : ℤ × ℤ // p.2 ≠ 0} => x.1.1 * y.1.2 = x.1.2 * y.1.1) := by
  sorry

end OMA.S_mse_611902
