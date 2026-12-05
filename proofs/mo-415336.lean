import OMAStatements.S_mo_415336
import Mathlib

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_mo_415336

theorem hom_eq {X Y : Type} (f g : X ⟶ Y) (h : ∀ x : X, f x = g x) : f = g := by
  ext x
  exact h x

abbrev BB : EnrichedCategory Type Unit where
  Hom _ _ := ZMod 3
  id _ := TypeCat.ofHom fun _ => (0 : ZMod 3)
  comp _ _ _ := TypeCat.ofHom fun p => (p.1 + p.2 : ZMod 3)
  id_comp _ _ := by
    refine hom_eq (X := ZMod 3) (Y := ZMod 3) _ _ (fun x => ?_)
    show (0 : ZMod 3) + x = x
    exact zero_add x
  comp_id _ _ := by
    refine hom_eq (X := ZMod 3) (Y := ZMod 3) _ _ (fun x => ?_)
    show x + (0 : ZMod 3) = x
    exact add_zero x
  assoc _ _ _ _ := by
    refine hom_eq (X := ZMod 3 × (ZMod 3 × ZMod 3)) (Y := ZMod 3) _ _ (fun x => ?_)
    show (x.1 + x.2.1) + x.2.2 = x.1 + (x.2.1 + x.2.2)
    exact add_assoc _ _ _

def gg : ∀ X Y : Unit, BB.Hom X Y ⟶ BB.Hom X Y := fun _ _ => TypeCat.ofHom fun a : ZMod 3 => -a

def qq : ∀ X Y : Unit, BB.Hom X Y ⟶ (Bool : Type) :=
  fun _ _ => TypeCat.ofHom fun a : ZMod 3 => decide (a = 0)

theorem pg : PreservesEnrichment BB BB gg := by
  refine ⟨fun X => ?_, fun X Y Z => ?_⟩
  · refine hom_eq (X := PUnit) (Y := ZMod 3) _ _ (fun x => ?_)
    show -(0 : ZMod 3) = 0
    exact neg_zero
  · refine hom_eq (X := ZMod 3 × ZMod 3) (Y := ZMod 3) _ _ (fun x => ?_)
    show -(x.1 + x.2) = -x.1 + -x.2
    exact neg_add _ _

theorem pid : PreservesEnrichment BB BB (fun _ _ => 𝟙 _) := by
  refine ⟨fun X => ?_, fun X Y Z => ?_⟩
  · simp
  · simp

theorem z3 (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  revert a
  decide

theorem coeq (X Y : Unit) : IsCoequalizer (𝟙 (BB.Hom X Y)) (gg X Y) (qq X Y) := by
  refine ⟨?_, fun Z k hk => ?_⟩
  · refine hom_eq (X := ZMod 3) (Y := Bool) _ _ (fun a => ?_)
    show decide (a = 0) = decide (-a = 0)
    simp
  · have h12 : k (1 : ZMod 3) = k (2 : ZMod 3) := by
      have h : k (1 : ZMod 3) = k (-(1 : ZMod 3)) := ConcreteCategory.congr_hom hk (1 : ZMod 3)
      have e : (-(1 : ZMod 3)) = 2 := by decide
      rw [e] at h
      exact h
    refine ⟨TypeCat.ofHom fun b : Bool => cond b (k (0 : ZMod 3)) (k (1 : ZMod 3)), ?_, ?_⟩
    · refine hom_eq (X := ZMod 3) (Y := Z) _ _ (fun a => ?_)
      rcases z3 a with rfl | rfl | rfl
      · rfl
      · rfl
      · exact h12
    · intro l hl
      refine hom_eq (X := Bool) (Y := Z) _ _ (fun b => ?_)
      cases b
      · exact ConcreteCategory.congr_hom hl (1 : ZMod 3)
      · exact ConcreteCategory.congr_hom hl (0 : ZMod 3)

end OMA.S_mo_415336

open OMA.S_mo_415336 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415336.main) := by
  intro H
  obtain ⟨E, e, hE⟩ := H Type Unit BB BB (fun _ _ => 𝟙 _) gg (fun _ _ => 𝟙 _) pid pg pid
    (fun _ _ => Category.comp_id _) (fun _ _ => Bool) qq coeq
  rcases E with ⟨EHom, Eid, Ecomp, h1, h2, h3⟩
  dsimp only at e
  subst e
  have hc := hE.2 () () ()
  have a1 := ConcreteCategory.congr_hom hc ((1, 1) : ZMod 3 × ZMod 3)
  have a2 := ConcreteCategory.congr_hom hc ((1, 2) : ZMod 3 × ZMod 3)
  have b1 : (false : Bool) = Ecomp () () () ((false, false) : Bool × Bool) := a1
  have b2 : (true : Bool) = Ecomp () () () ((false, false) : Bool × Bool) := a2
  exact Bool.false_ne_true (b1.trans b2.symm)

