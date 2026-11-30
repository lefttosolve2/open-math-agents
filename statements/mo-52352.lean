import Mathlib

/-!
# Descent through the cuspidal cubic

Sándor Kovács, answer to MathOverflow 52352.
https://mathoverflow.net/a/52359

The identity on the affine line does not descend through the cusp parametrization.
Moreover, composing any family over the affine line with this parametrization
cannot give a group scheme over the cusp, since the composite has no section.
-/

namespace OMA.S_mo_52352

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable def cuspRing (k : Type*) [Field k] : Subalgebra k k[X] :=
  Algebra.adjoin k {X ^ 2, X ^ 3}

noncomputable def cuspMap (k : Type*) [Field k] :
    Spec (CommRingCat.of k[X]) ⟶ Spec (CommRingCat.of (cuspRing k)) :=
  Spec.map (CommRingCat.ofHom (cuspRing k).val.toRingHom)

theorem main : ∀ (k : Type*) [Field k],
    (¬ ∃ f : Spec (CommRingCat.of (cuspRing k)) ⟶ Spec (CommRingCat.of k[X]),
      cuspMap k ≫ f = 𝟙 _) ∧
    (∀ (Y : Scheme) (p : Y ⟶ Spec (CommRingCat.of k[X])),
      ¬ ∃ e : Spec (CommRingCat.of (cuspRing k)) ⟶ Y, e ≫ p ≫ cuspMap k = 𝟙 _) := by
  sorry

end OMA.S_mo_52352
