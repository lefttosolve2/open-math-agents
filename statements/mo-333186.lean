import Mathlib

namespace OMA.S_mo_333186

open CategoryTheory AlgebraicGeometry

universe u

open Scheme.Modules

noncomputable def structureSheaf (S : Scheme.{u}) : S.Modules :=
  SheafOfModules.unit S.ringCatSheaf

def vectorBundle {S : Scheme.{u}} (E : S.Modules) : Prop :=
  ∀ x : S, ∃ U : S.Opens, x ∈ U ∧ ∃ n : ℕ,
    Nonempty ((pullback U.ι).obj E ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin n)))

/-- In the quotient convention, a line quotient lies outside ℙ(F) exactly
when its restriction to the structure sheaf is an isomorphism. Using this
isomorphism to identify the quotient with the structure sheaf gives a
retraction of the pulled-back inclusion. The complement is affine exactly
when an affine scheme represents these retractions. -/
def affineComplement {S : Scheme.{u}} {E : S.Modules}
    (i : structureSheaf S ⟶ E) : Prop :=
  ∃ (X : Scheme.{u}) (p : X ⟶ S)
    (r : (pullback p).obj E ⟶ (pullback p).obj (structureSheaf S)),
    IsAffine X ∧ (pullback p).map i ≫ r = 𝟙 _ ∧
    ∀ (T : Scheme.{u}) (f : T ⟶ S)
      (s : (pullback f).obj E ⟶ (pullback f).obj (structureSheaf S)),
      (pullback f).map i ≫ s = 𝟙 _ →
      ∃! g : T ⟶ X, ∃ h : g ≫ p = f,
        (pullbackComp g p).inv.app E ≫ (pullback g).map r ≫
          (pullbackComp g p).hom.app (structureSheaf S) = h.symm ▸ s

theorem main : ∀ (k : Type u) [Field k] (S : Scheme.{u})
    (π : S ⟶ Spec (CommRingCat.of k)), LocallyOfFiniteType π → QuasiCompact π →
    ∀ (E F : S.Modules), vectorBundle E → vectorBundle F →
    ∀ (i : structureSheaf S ⟶ E) (q : E ⟶ F) (w : i ≫ q = 0),
    (ShortComplex.mk i q w).ShortExact → affineComplement i := by sorry

end OMA.S_mo_333186
