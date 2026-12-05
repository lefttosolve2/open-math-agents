import Mathlib

/-!
# Two polynomials over a field that agree at infinitely many points are equal

The question asks for a proof that for `f, g ∈ F[x]` with `F` an infinite field, if `f(a) = g(a)` for infinitely many `a ∈ F`, then `f = g`.
Formalized here: for any field `F` and polynomials `f, g`, if the set of `a` with `f(a) = g(a)` is infinite, then `f = g`.

Source: https://math.stackexchange.com/questions/1048887
-/

namespace OMA.S_mse_1048887

theorem main : ∀ (F : Type) [Field F] (f g : Polynomial F), Set.Infinite {a : F | f.eval a = g.eval a} → f = g := by
  sorry

end OMA.S_mse_1048887
