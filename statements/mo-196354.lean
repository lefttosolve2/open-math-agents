import Mathlib

/-!
# Equivariant model structure on `G-Gpd`

Source: https://mathoverflow.net/questions/196354

For a group `G`, denote by `G-Gpd` the presheaf category `[BG, Gpd]` of small groupoids equipped
with a `G`-action, where `Gpd` (`Grpd.{0, 0}`) carries its natural (canonical) model structure:
weak equivalences are equivalences of groupoids, fibrations are isofibrations, and cofibrations are
the morphisms having the left lifting property with respect to all acyclic fibrations (equivalently,
functors injective on objects).

Following B. Guillou, *A short note on models for equivariant homotopy theory* (Definitions 3.6 and
3.7), for each subgroup `H ≤ G` the `H`-fixed points functor `(-)^H : G-Gpd ⥤ Gpd` is the composite
of restriction to `H` with a right adjoint to the trivial `H`-action functor `Gpd ⥤ H-Gpd` (sending
a `G`-groupoid to the limit of its underlying `H`-diagram), and for each subgroup `K ≤ G` the orbit
functor `G/K × (-) : Gpd ⥤ G-Gpd` is a left adjoint to `(-)^K`. The `H`-fixed points functor is
called *cellular* if:
1. for every subgroup `K ≤ G` and every cofibration `f : X ⟶ Y` in `Gpd`, it preserves pushouts in
   `G-Gpd` along `1 × f : G/K × X ⟶ G/K × Y` (with `X` and `Y` trivial); and
2. it preserves directed colimits in `G-Gpd` of diagrams whose transition maps are cofibrations as
   morphisms in `Gpd`.

This formalizes the question asking whether the cellularity condition holds for the `H`-fixed points
functors on `G-Gpd` (for every group `G` and every subgroup `H ≤ G`) when starting from the natural
model structure on `Gpd`.
-/

namespace OMA.S_mo_196354

open CategoryTheory

/-- Weak equivalences in the natural model structure on small groupoids `Grpd.{0, 0}`:
equivalences of groupoids. -/
def IsWeakEquivalence {X Y : Grpd.{0, 0}} (f : X ⟶ Y) : Prop :=
  f.IsEquivalence

/-- Fibrations in the natural model structure on `Grpd.{0, 0}`: isofibrations. -/
def IsFibration {X Y : Grpd.{0, 0}} (f : X ⟶ Y) : Prop :=
  ∀ (x : X) {y : Y} (e : f.obj x ≅ y),
    ∃ (x' : X) (φ : x ≅ x') (h : f.obj x' = y),
      f.mapIso φ ≪≫ eqToIso h = e

/-- Acyclic fibrations in the natural model structure on `Grpd.{0, 0}`. -/
def IsAcyclicFibration {X Y : Grpd.{0, 0}} (f : X ⟶ Y) : Prop :=
  IsFibration f ∧ IsWeakEquivalence f

/-- Cofibrations in the natural model structure on `Grpd.{0, 0}`: morphisms with the left lifting
property against all acyclic fibrations. -/
def IsCofibration {X Y : Grpd.{0, 0}} (f : X ⟶ Y) : Prop :=
  ∀ ⦃E B : Grpd.{0, 0}⦄ (p : E ⟶ B), IsAcyclicFibration p → HasLiftingProperty f p

/-- The presheaf category `[BG, Gpd]` of small `G`-groupoids. -/
abbrev GGrpd (G : Type) [Group G] : Type 1 :=
  (SingleObj G)ᵒᵖ ⥤ Grpd.{0, 0}

/-- Restriction of `G`-groupoids along the inclusion of a subgroup `H ≤ G`. -/
def restrictSubgroup {G : Type} [Group G] (H : Subgroup G) : GGrpd G ⥤ GGrpd H :=
  (Functor.whiskeringLeft (SingleObj H)ᵒᵖ (SingleObj G)ᵒᵖ Grpd.{0, 0}).obj
    (SingleObj.mapHom H G H.subtype).op

/-- The trivial `H`-action functor sending a small groupoid to the constant presheaf on `BH`. -/
def trivialAction (H : Type) [Group H] : Grpd.{0, 0} ⥤ GGrpd H :=
  Functor.const (SingleObj H)ᵒᵖ

/-- Condition (1) of Guillou's Definition 3.7: `F` preserves pushouts in `G-Gpd` along all
morphisms `1 × f : G/K × X ⟶ G/K × Y` for `K ≤ G` and cofibrations `f : X ⟶ Y` in `Gpd`. -/
def PreservesOrbitCofibrationPushouts {G : Type} [Group G]
    (F : GGrpd G ⥤ Grpd.{0, 0}) : Prop :=
  ∀ (K : Subgroup G) (invK : GGrpd K ⥤ Grpd.{0, 0}) (orbitK : Grpd.{0, 0} ⥤ GGrpd G),
    Nonempty (trivialAction K ⊣ invK) →
    Nonempty (orbitK ⊣ restrictSubgroup K ⋙ invK) →
    ∀ ⦃X Y : Grpd.{0, 0}⦄ (f : X ⟶ Y), IsCofibration f →
    ∀ ⦃Z : GGrpd G⦄ (g : orbitK.obj X ⟶ Z),
      Limits.PreservesColimit (Limits.span (orbitK.map f) g) F

/-- Condition (2) of Guillou's Definition 3.7: `F` preserves directed colimits in `G-Gpd` of
diagrams whose transition maps are underlying cofibrations in `Gpd`. -/
def PreservesDirectedCofibrationColimits {G : Type} [Group G]
    (F : GGrpd G ⥤ Grpd.{0, 0}) : Prop :=
  ∀ (ι : Type) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (D : ι ⥤ GGrpd G),
    (∀ ⦃i j : ι⦄ (h : i ⟶ j),
      IsCofibration ((D.map h).app (Opposite.op (SingleObj.star G)))) →
    Limits.PreservesColimit D F

/-- Cellularity of a functor `F : G-Gpd ⥤ Gpd` in the sense of Guillou's Definition 3.7. -/
def IsCellular {G : Type} [Group G] (F : GGrpd G ⥤ Grpd.{0, 0}) : Prop :=
  PreservesOrbitCofibrationPushouts F ∧ PreservesDirectedCofibrationColimits F

/-- For every group `G` and every subgroup `H ≤ G`, the `H`-fixed points functor on `G-Gpd` is
cellular with respect to the natural model structure on `Gpd`. -/
theorem main :
    ∀ (G : Type) [Group G] (H : Subgroup G) (invH : GGrpd H ⥤ Grpd.{0, 0}),
      Nonempty (trivialAction H ⊣ invH) →
      IsCellular (restrictSubgroup H ⋙ invH) := by
  sorry

end OMA.S_mo_196354
