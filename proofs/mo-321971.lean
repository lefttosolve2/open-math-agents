import OMAStatements.S_mo_321971
import Mathlib

open CategoryTheory
open OMA.S_mo_321971

namespace OMA.P_mo_321971

universe w w' v₁ v₂ u₁ u₂

/-- The terminal category with objects in `Type w` and morphisms in `Type w'`. -/
def oneCat : Category.{w'} PUnit.{w+1} where
  Hom _ _ := PUnit.{w'+1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- The functor from the terminal category picking out the object `a`. -/
def pt {C : Type u₁} [Category.{v₁} C] (a : C) :
    @Functor PUnit.{w+1} oneCat.{w, w'} C _ :=
  letI := oneCat.{w, w'}
  { obj := fun _ => a
    map := fun _ => 𝟙 a }

/-- The natural transformation between point functors given by a morphism. -/
def ptMap {C : Type u₁} [Category.{v₁} C] {a b : C} (f : a ⟶ b) :
    letI := oneCat.{w, w'}
    pt.{w, w'} a ⟶ pt.{w, w'} b :=
  letI := oneCat.{w, w'}
  { app := fun _ => f
    naturality := by intros; simp [pt] }

/-- Forward direction. -/
theorem forward {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)
    (h : Pseudomonic.{w, w'} F) : F.Faithful ∧ FullOnIsos F := by
  letI := oneCat.{w, w'}
  obtain ⟨h1, h2⟩ := h PUnit.{w+1}
  refine ⟨⟨fun {a b} f g hfg => ?_⟩, fun a b g => ?_⟩
  · have := h1 _ _ (ptMap.{w, w'} f) (ptMap.{w, w'} g) (by
      ext x; exact hfg)
    exact congrArg (fun α => NatTrans.app α PUnit.unit) this
  · let e : pt.{w, w'} a ⋙ F ≅ pt.{w, w'} b ⋙ F :=
      NatIso.ofComponents (fun _ => g) (by intros; simp [pt])
    have he : ∀ x, e.hom.app x = g.hom := fun _ => rfl
    obtain ⟨e', he'⟩ := h2 (pt.{w, w'} a) (pt.{w, w'} b) e
    refine ⟨e'.app PUnit.unit, ?_⟩
    ext
    have := congrArg (fun i => NatTrans.app i.hom PUnit.unit) he'
    exact this.trans (he _)

/-- Backward direction. -/
theorem backward {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)
    (h : F.Faithful ∧ FullOnIsos F) : Pseudomonic.{w, w'} F := by
  obtain ⟨hf, hi⟩ := h
  intro X _
  refine ⟨fun G H α β hab => ?_, fun G H e => ?_⟩
  · ext x
    apply F.map_injective
    exact congrArg (fun γ => NatTrans.app γ x) hab
  · choose c hc using fun x => hi (G.obj x) (H.obj x) (e.app x)
    refine ⟨NatIso.ofComponents c (fun {x y} f => ?_), ?_⟩
    · apply F.map_injective
      have h1 := congrArg Iso.hom (hc x)
      have h2 := congrArg Iso.hom (hc y)
      simp only [Functor.mapIso_hom] at h1 h2
      simp only [Functor.map_comp, h1, h2]
      exact e.hom.naturality f
    · ext x
      have h1 := congrArg Iso.hom (hc x)
      simpa using h1

end OMA.P_mo_321971

theorem OMA.solution : type_of% @OMA.S_mo_321971.main := by
  intro C _ D _ F
  exact ⟨OMA.P_mo_321971.forward F, OMA.P_mo_321971.backward F⟩
