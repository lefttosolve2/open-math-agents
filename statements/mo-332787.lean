import Mathlib

/-!
# Separated presheaves over varying sites

Source: https://mathoverflow.net/questions/332787

The question. Consider the category whose objects are pairs (B, P) with B a site (a small
category with a Grothendieck topology) and P a presheaf of sets on B, and whose morphisms
(B, P) to (B', P') are pairs (f, a) of a functor f from B to B' and a natural transformation
a from P to P' composed with f. Is the full subcategory of the pairs with P separated (for
the topology of B) a reflective subcategory?

Compatibility. The question puts no condition linking f to the two topologies. In the
comments a reader asked whether such a compatibility is imposed; the asker replied that they
had not thought it necessary but would impose one if that makes the property true, and the
reader answered that something is needed and pointed to morphisms of sites. Without any
compatibility the topology plays no role in the morphisms at all, so we impose the
compatibility the comments point to, in two forms, and prove the claim for both:
* `SitePsh`: f is cover-preserving (Mathlib's CoverPreserving: the image of every covering
  sieve generates a covering sieve);
* `SiteMorPsh`: f is a morphism of sites in the sense of the nLab page cited in the
  comments, that is cover-preserving and representably flat (Mathlib's RepresentablyFlat).
The dual notion also mentioned in a comment (functors reflecting covers) is not treated.

Encoding choices.
* A site is a small category in universe u (a Cat.{u, u}) with a Mathlib Grothendieck
  topology; presheaves take values in Type u.
* A morphism is a triple: the functor f, the proof that it is compatible, and a natural
  transformation from P to f.op composed with P'. Composition is (g after f, a followed by
  b whiskered by f); identities are (id, id).
* Separated means Mathlib's Presieve.IsSeparated for the topology of the object.
* Reflective means Mathlib's Reflective: the inclusion of the full subcategory has a left
  adjoint (it is automatically full and faithful). We assert Nonempty of this structure for
  both categories.

MathOverflow status: no answer; the comments only discuss which compatibility to impose.

Credit: @mjkang-estrella
-/

universe u

namespace OMA.S_mo_332787
open CategoryTheory

/-- A site together with a presheaf of sets on it. -/
structure SitePsh where
  B : Cat.{u, u}
  J : GrothendieckTopology B
  P : (B : Type u)ᵒᵖ ⥤ Type u

/-- Morphisms with a cover-preserving functor. -/
structure SitePsh.Hom (X Y : SitePsh.{u}) where
  f : X.B ⥤ Y.B
  cover : CoverPreserving X.J Y.J f
  α : X.P ⟶ f.op ⋙ Y.P

instance : Category SitePsh.{u} where
  Hom := SitePsh.Hom
  id X := ⟨𝟭 _, idCoverPreserving X.J, 𝟙 X.P⟩
  comp F G := ⟨F.f ⋙ G.f, F.cover.comp _ _ G.cover, F.α ≫ Functor.whiskerLeft F.f.op G.α⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The separated objects of `SitePsh`. -/
def separatedObj : ObjectProperty SitePsh.{u} := fun X => Presieve.IsSeparated X.J X.P

/-- The same objects, with morphisms of sites (cover-preserving and representably flat). -/
structure SiteMorPsh where
  obj : SitePsh.{u}

/-- Morphisms whose functor is a morphism of sites. -/
structure SiteMorPsh.Hom (X Y : SiteMorPsh.{u}) where
  f : X.obj.B ⥤ Y.obj.B
  cover : CoverPreserving X.obj.J Y.obj.J f
  flat : RepresentablyFlat f
  α : X.obj.P ⟶ f.op ⋙ Y.obj.P

instance : Category SiteMorPsh.{u} where
  Hom := SiteMorPsh.Hom
  id X := ⟨𝟭 _, idCoverPreserving X.obj.J, RepresentablyFlat.id, 𝟙 X.obj.P⟩
  comp F G := ⟨F.f ⋙ G.f, F.cover.comp _ _ G.cover,
    (by have := F.flat; have := G.flat; exact inferInstance),
    F.α ≫ Functor.whiskerLeft F.f.op G.α⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The separated objects of `SiteMorPsh`. -/
def separatedObjF : ObjectProperty SiteMorPsh.{u} :=
  fun X => Presieve.IsSeparated X.obj.J X.obj.P

theorem main : Nonempty (Reflective (separatedObj.{u}).ι) ∧
    Nonempty (Reflective (separatedObjF.{u}).ι) := by sorry

end OMA.S_mo_332787
