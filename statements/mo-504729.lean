import Mathlib

/-!
# Non-separated finite type morphism with affine and irreducible fibres?

Source: https://mathoverflow.net/questions/504729

Here a finite-type morphism is a quasi-compact morphism locally of finite type.
The fibre over a point is the pullback over the spectrum of its residue field.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_504729

theorem main :
    ∀ (X S : Scheme.{0}) (f : X ⟶ S),
      IsNoetherian X → IsNoetherian S → IsAffine S →
      QuasiCompact f → LocallyOfFiniteType f →
      (∀ s : S, IsAffine (f.fiber s) ∧ IrreducibleSpace (f.fiber s)) →
      X.IsSeparated := by
  sorry

end OMA.S_mo_504729
