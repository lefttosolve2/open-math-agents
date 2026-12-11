import Mathlib

/-!
# Projective tensor product vs Condensed tensor product

Source: https://mathoverflow.net/questions/492494

For (compactly generated) topological abelian groups `X` and `Y`, their (uncompleted) projective
tensor product `X ⊗ Y` carries the finest topological abelian group topology for which the
canonical biadditive map `X × Y → X ⊗[ℤ] Y` is jointly continuous. On the other hand, one has the
condensation of topological abelian groups into Clausen–Scholze condensed abelian groups
(`CondensedAb`), where the tensor product of condensed abelian groups is defined as the
sheafification of the presheaf tensor product.

The question asks: assuming `X` and `Y` are compactly generated topological abelian groups and
`X × Y` is also compactly generated, does the condensation of the projective tensor product
coincide with the tensor product of the condensations?

Formalization choices:
* Following `Mathlib.Condensed.Module` and `Mathlib.Condensed.TopCatAdjunction`, condensed abelian
  groups are `CondensedAb.{u}` (sheaves of `ULift.{u + 1} ℤ`-modules on `CompHaus.{u}` for the
  coherent topology), and `u`-compactly generated topological abelian groups in `Type (u + 1)` are
  given by `TopologicalSpace`, `AddCommGroup`, `IsTopologicalAddGroup`, and
  `UCompactlyGeneratedSpace.{u}` (assumed for `X`, `Y`, and `X × Y`).
* `ProjTensor X Y` equips `X ⊗[ℤ] Y` with the finest (`sInf`) topological abelian group topology
  making `(x, y) ↦ x ⊗ₜ[ℤ] y` jointly continuous. (Note that passing to the `u`-compactly
  generated core leaves continuous maps from every `S : CompHaus.{u}`, and hence condensation,
  unchanged.)
* `condense X` is the condensed abelian group `S ↦ C(S, X)` with pointwise group operations, and
  `condensedTensor M N` is the sheafification of the pointwise presheaf tensor product
  `M.obj ⊗ N.obj`. Coincidence is stated as existence of an isomorphism in `CondensedAb.{u}`.
-/

namespace OMA.S_mo_492494

open CategoryTheory Opposite MonoidalCategory Topology
open scoped TensorProduct

universe u

/-- The uncompleted algebraic tensor product `X ⊗[ℤ] Y` of two abelian groups, serving as the
carrier of the projective tensor product topology. -/
def ProjTensor (X Y : Type*) [AddCommGroup X] [AddCommGroup Y] : Type _ :=
  X ⊗[ℤ] Y

namespace ProjTensor

instance instAddCommGroup (X Y : Type*) [AddCommGroup X] [AddCommGroup Y] :
    AddCommGroup (ProjTensor X Y) :=
  inferInstanceAs (AddCommGroup (X ⊗[ℤ] Y))

/-- The canonical biadditive map `X × Y → X ⊗[ℤ] Y`. -/
def tmul (X Y : Type*) [AddCommGroup X] [AddCommGroup Y] (p : X × Y) : ProjTensor X Y :=
  show X ⊗[ℤ] Y from p.1 ⊗ₜ[ℤ] p.2

/-- The finest topological abelian group topology on `X ⊗[ℤ] Y` for which the canonical map
`X × Y → X ⊗[ℤ] Y` is jointly continuous. -/
instance instTopologicalSpace (X Y : Type*) [TopologicalSpace X] [AddCommGroup X]
    [TopologicalSpace Y] [AddCommGroup Y] : TopologicalSpace (ProjTensor X Y) :=
  sInf {t : TopologicalSpace (ProjTensor X Y) |
    @IsTopologicalAddGroup (ProjTensor X Y) t (instAddCommGroup X Y).toAddGroup ∧
      @Continuous (X × Y) (ProjTensor X Y) instTopologicalSpaceProd t (tmul X Y)}

instance instIsTopologicalAddGroup (X Y : Type*) [TopologicalSpace X] [AddCommGroup X]
    [TopologicalSpace Y] [AddCommGroup Y] : IsTopologicalAddGroup (ProjTensor X Y) :=
  topologicalAddGroup_sInf fun _ ht => ht.1

end ProjTensor

/-- The canonical `ULift.{u + 1} ℤ`-module structure on an abelian group in `Type (u + 1)`. -/
abbrev uliftIntModule (A : Type (u + 1)) [AddCommGroup A] : Module (ULift.{u + 1} ℤ) A :=
  Module.compHom A (ULift.ringEquiv (R := ℤ)).toRingHom

/-- The presheaf of `ULift ℤ`-modules sending a compact Hausdorff space `S` to `C(S, X)`. -/
def condensePresheaf (X : Type (u + 1)) [TopologicalSpace X] [AddCommGroup X]
    [IsTopologicalAddGroup X] : CompHaus.{u}ᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} ℤ) where
  obj S := @ModuleCat.of (ULift.{u + 1} ℤ) _ C(S.unop, X) _ (uliftIntModule.{u} C(S.unop, X))
  map {S T} f :=
    letI : Module (ULift.{u + 1} ℤ) C(S.unop, X) := uliftIntModule.{u} C(S.unop, X)
    letI : Module (ULift.{u + 1} ℤ) C(T.unop, X) := uliftIntModule.{u} C(T.unop, X)
    ModuleCat.ofHom
      { toFun := fun g => g.comp f.unop.hom.hom
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The condensation of a topological abelian group `X` as a condensed abelian group
(`CondensedAb.{u}`), sending each compact Hausdorff space `S` to `C(S, X)`. -/
noncomputable def condense (X : Type (u + 1)) [TopologicalSpace X] [AddCommGroup X]
    [IsTopologicalAddGroup X] : CondensedAb.{u} where
  obj := condensePresheaf.{u} X
  property :=
    (Presheaf.isSheaf_iff_isSheaf_comp (coherentTopology CompHaus.{u})
      (condensePresheaf.{u} X) (forget (ModuleCat.{u + 1} (ULift.{u + 1} ℤ)))).mpr
      ((Presheaf.isSheaf_of_iso_iff (NatIso.ofComponents
        (fun _ => Iso.refl _) (fun _ => rfl))).mp
        (TopCat.toCondensedSet.{u} (TopCat.of X)).property)

/-- The tensor product of two condensed abelian groups, defined as the sheafification of their
presheaf tensor product. -/
noncomputable def condensedTensor (M N : CondensedAb.{u}) : CondensedAb.{u} :=
  (presheafToSheaf (coherentTopology CompHaus.{u})
    (ModuleCat.{u + 1} (ULift.{u + 1} ℤ))).obj (M.obj ⊗ N.obj)

/-- For all compactly generated topological abelian groups `X` and `Y` with `X × Y` also
compactly generated, the condensation of the (uncompleted) projective tensor product `X ⊗ Y`
is isomorphic in `CondensedAb` to the condensed tensor product of `condense X` and
`condense Y`. -/
theorem main :
    ∀ (X Y : Type (u + 1)) [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
      [UCompactlyGeneratedSpace.{u} X] [TopologicalSpace Y] [AddCommGroup Y]
      [IsTopologicalAddGroup Y] [UCompactlyGeneratedSpace.{u} Y]
      [UCompactlyGeneratedSpace.{u} (X × Y)],
      Nonempty (condense.{u} (ProjTensor X Y) ≅
        condensedTensor.{u} (condense.{u} X) (condense.{u} Y)) := by
  sorry

end OMA.S_mo_492494
