import Mathlib

namespace OMA.S_mo_263722

open CategoryTheory AlgebraicGeometry

noncomputable def freeModule (X : Scheme.{0}) (E : TopCat.Sheaf (Type 0) X) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModules.freeObj E.obj)

def IsLocallyConstantSheaf (X : TopCat.{0}) (E : TopCat.Sheaf (Type 0) X) : Prop :=
  ∀ x : X, ∃ U : TopologicalSpace.Opens X, x ∈ U ∧
    Sheaf.IsConstant (Opens.grothendieckTopology ↑U)
      ((TopCat.Sheaf.pullback (Type 0)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of U ⟶ X)).obj E)

theorem main :
    ∀ (X : Scheme.{0}) (E : TopCat.Sheaf (Type 0) X),
      (freeModule X E).IsQuasicoherent → IsLocallyConstantSheaf X E := by
  sorry

end OMA.S_mo_263722
