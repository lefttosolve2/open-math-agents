import Mathlib

/-!
# Families over Artin Rings and Deformations

Source: https://mathoverflow.net/questions/334882

Let `k` be an algebraically closed field and `X` a scheme over `k` representing a class of
mutually isomorphic `k`-schemes, with nontrivial deformations (e.g. a smooth, proper, integral
`k`-scheme with nontrivial first-order deformations). For a local Artinian `k`-algebra `A` with
residue field `k`, a family over `A` with fiber isomorphic to `X` is a flat morphism
`π : 𝒳 ⟶ Spec A` whose closed fiber is isomorphic to `X` over `Spec k`, while a deformation of `X`
over `A` fixes a `k`-isomorphism `ι : 𝒳 ×_{Spec A} Spec k ≅ X`.

The natural forgetful map from isomorphism classes of deformations of `X` over `A` to isomorphism
classes of such families over `A` is canonically surjective; `main` states that it is also
injective (hence bijective), i.e., any two deformations whose underlying families over `A` are
isomorphic are already isomorphic as deformations.
-/

namespace OMA.S_mo_334882

open AlgebraicGeometry CategoryTheory Limits

/-- An isomorphism of schemes over a fixed base scheme `S`. -/
structure IsoOver {S X Y : Scheme.{0}} (fX : X ⟶ S) (fY : Y ⟶ S) where
  /-- The underlying scheme isomorphism. -/
  iso : X ≅ Y
  /-- Compatibility with the structure morphisms to `S`. -/
  w : iso.hom ≫ fY = fX

/-- The closed point immersion `Spec k ⟶ Spec A` induced by the residue-field augmentation. -/
noncomputable def specAug {k A : Type} [Field k] [CommRing A] [Algebra k A] (aug : A →ₐ[k] k) :
    Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom aug.toRingHom)

/-- A flat family over `Spec A` whose closed fiber is isomorphic to `X` over `Spec k`. -/
structure Family {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of k)) (aug : A →ₐ[k] k) where
  /-- The total space of the family. -/
  total : Scheme.{0}
  /-- The structure morphism to `Spec A`. -/
  proj : total ⟶ Spec (CommRingCat.of A)
  /-- Flatness of the family over `Spec A`. -/
  flat : Flat proj
  /-- Existence of a `k`-scheme isomorphism from the closed fiber to `X`. -/
  fiber_iso : Nonempty (IsoOver (pullback.snd proj (specAug aug)) fX)

/-- Two families over `Spec A` are isomorphic if their total spaces are isomorphic over `Spec A`. -/
def FamilyIso {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {X : Scheme.{0}} {fX : X ⟶ Spec (CommRingCat.of k)} {aug : A →ₐ[k] k}
    (F₁ F₂ : Family fX aug) : Prop :=
  Nonempty (IsoOver F₁.proj F₂.proj)

/-- A deformation of `X` over `Spec A`: a flat family equipped with a fixed isomorphism from the
closed fiber to `X` over `Spec k`. -/
structure Deformation {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of k)) (aug : A →ₐ[k] k) where
  /-- The total space of the deformation. -/
  total : Scheme.{0}
  /-- The structure morphism to `Spec A`. -/
  proj : total ⟶ Spec (CommRingCat.of A)
  /-- Flatness of the deformation over `Spec A`. -/
  flat : Flat proj
  /-- The fixed `k`-scheme isomorphism from the closed fiber to `X`. -/
  fiberIso : IsoOver (pullback.snd proj (specAug aug)) fX

/-- Forget the fixed closed-fiber identification of a deformation. -/
def Deformation.toFamily {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {X : Scheme.{0}} {fX : X ⟶ Spec (CommRingCat.of k)} {aug : A →ₐ[k] k}
    (D : Deformation fX aug) : Family fX aug :=
  ⟨D.total, D.proj, D.flat, ⟨D.fiberIso⟩⟩

/-- Two deformations of `X` over `Spec A` are isomorphic if there is an `A`-scheme isomorphism
between their total spaces commuting with the fixed closed-fiber identifications. -/
def DeformationIso {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {X : Scheme.{0}} {fX : X ⟶ Spec (CommRingCat.of k)} {aug : A →ₐ[k] k}
    (D₁ D₂ : Deformation fX aug) : Prop :=
  ∃ e : IsoOver D₁.proj D₂.proj,
    pullback.map D₁.proj (specAug aug) D₂.proj (specAug aug)
      e.iso.hom (𝟙 _) (𝟙 _)
      ((Category.comp_id D₁.proj).trans e.w.symm)
      ((Category.comp_id (specAug aug)).trans (Category.id_comp (specAug aug)).symm) ≫
      D₂.fiberIso.iso.hom = D₁.fiberIso.iso.hom

/-- `X` admits nontrivial deformations over `A`: there exist at least two non-isomorphic
deformations of `X` over `A`. -/
def HasNontrivialDeformation {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of k)) (aug : A →ₐ[k] k) : Prop :=
  ∃ D₁ D₂ : Deformation fX aug, ¬ DeformationIso D₁ D₂

/-- MathOverflow 334882: for a smooth, proper, integral scheme `X` over an algebraically closed
field `k` of characteristic zero and a local Artinian `k`-algebra `A` with residue field `k` over
which `X` has nontrivial deformations, isomorphism classes of deformations of `X` over `A` agree
with isomorphism classes of flat families over `A` whose closed fiber is isomorphic to `X`. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
      (X : Scheme.{0}) (fX : X ⟶ Spec (CommRingCat.of k))
      [Smooth fX] [IsProper fX] [IsIntegral X]
      (A : Type) [CommRing A] [Algebra k A]
      [IsLocalRing A] [IsArtinianRing A] [Module.Finite k A]
      (aug : A →ₐ[k] k),
      (∀ a : A, aug a = 0 ↔ a ∈ IsLocalRing.maximalIdeal A) →
      HasNontrivialDeformation fX aug →
      ∀ (D₁ D₂ : Deformation fX aug),
        FamilyIso D₁.toFamily D₂.toFamily → DeformationIso D₁ D₂ := by
  sorry

end OMA.S_mo_334882
