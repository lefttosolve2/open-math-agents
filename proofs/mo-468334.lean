import OMAStatements.S_mo_468334
import Mathlib

open OMA.S_mo_468334

universe u

open CategoryTheory CategoryTheory.Idempotents

/-!
Counterexample, following the accepted MathOverflow answer by varkor: the inclusion
`toKaroubi` of a category into its idempotent (Cauchy) completion is pseudomonic (it is fully
faithful) and pseudoepic (precomposition with it is fully faithful, Mathlib's
`whiskeringLeftObjToKaroubiFullyFaithful`), but for the one-object category with endomorphism
monoid `(ZMod 2, *)` it is not an equivalence: the Karoubi object split by the idempotent `0`
is not isomorphic to any object in the image.
-/

namespace OMA.P_mo_468334

/-- One object, endomorphisms the multiplicative monoid of `ZMod 2`. -/
def Pt : Type u := PUnit.{u+1}

instance ptCat : Category.{u} Pt.{u} where
  Hom _ _ := ULift.{u} (ZMod 2)
  id _ := ⟨1⟩
  comp f g := ⟨f.down * g.down⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp [mul_assoc]

lemma pt_id (x : Pt.{u}) : (𝟙 x : x ⟶ x) = ⟨1⟩ := rfl
lemma pt_comp {x y z : Pt.{u}} (f : x ⟶ y) (g : y ⟶ z) : f ≫ g = ⟨f.down * g.down⟩ := rfl

def pt0 : Pt.{u} := PUnit.unit

/-- The Karoubi object given by the idempotent `0`. -/
def K0 : Karoubi Pt.{u} where
  X := pt0
  p := (⟨0⟩ : pt0 ⟶ pt0)
  idem := by rw [pt_comp]; simp

lemma not_iso (x : Pt.{u}) (e : (toKaroubi Pt.{u}).obj x ≅ K0) : False := by
  have h := congrArg Karoubi.Hom.f e.hom_inv_id
  have h1 := e.hom.comm
  have h2 : (e.hom ≫ e.inv).f = e.hom.f ≫ e.inv.f := rfl
  rw [h2] at h
  simp only [Karoubi.id_f] at h
  have : e.hom.f = (⟨0⟩ : x ⟶ pt0) := by
    rw [← h1]; show (⟨_ * (_ * 0)⟩ : x ⟶ pt0) = _; simp
  rw [this, pt_comp] at h
  have h3 := congrArg ULift.down h
  have h4 : ((toKaroubi Pt.{u}).obj x).p = 𝟙 x := rfl
  rw [h4, pt_id] at h3
  simp at h3

end OMA.P_mo_468334

open OMA.P_mo_468334

theorem OMA.P_mo_468334.disproof_aux :
    ¬ (∀ (C : Type u) [Category.{u} C] (D : Type u) [Category.{u} D] (F : C ⥤ D),
      Pseudomonic F → Pseudoepic F → F.IsEquivalence) := by
  intro H
  have hF : (toKaroubi Pt.{u}).FullyFaithful := Functor.FullyFaithful.ofFullyFaithful _
  have pm : Pseudomonic (toKaroubi Pt.{u}) := by
    intro X _ φ ψ
    have hW := hF.whiskeringRight X
    refine ⟨fun α β h => hW.map_injective h, fun β => ⟨hW.preimageIso β, ?_⟩⟩
    ext1
    exact (hW.map_preimage β.hom).symm
  have pe : Pseudoepic (toKaroubi Pt.{u}) := by
    intro X _ φ ψ
    have hW := whiskeringLeftObjToKaroubiFullyFaithful (C := Pt.{u}) (D := X)
    refine ⟨fun α β h => hW.map_injective h, fun β => ⟨hW.preimageIso β, ?_⟩⟩
    ext1
    exact (hW.map_preimage β.hom).symm
  have := H _ _ _ pm pe
  exact not_iso _ ((toKaroubi Pt.{u}).objObjPreimageIso K0)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468334.main) := OMA.P_mo_468334.disproof_aux
