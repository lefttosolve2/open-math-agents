import OMAStatements.S_mo_268602
import Mathlib

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal

namespace P14J6M268602

universe uC uD vC vD

theorem key {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (F : C ⥤ D) [F.Monoidal] (X Y : C) (a : 𝟙_ C ⟶ (ihom X).obj Y) :
    (ε F ≫ F.map a) ≫ OMA.S_mo_268602.comparison F X Y =
      MonoidalClosed.curry ((ρ_ (F.obj X)).hom ≫ F.map ((ρ_ X).inv ≫ MonoidalClosed.uncurry a)) := by
  rw [OMA.S_mo_268602.comparison, ← MonoidalClosed.curry_natural_left]
  congr 1
  simp [MonoidalClosed.uncurry_eq]

end P14J6M268602

theorem OMA.solution : type_of% @OMA.S_mo_268602.main := by
  intro C D _ _ _ _ _ _ F _ _ hsep hsurj X Y
  constructor
  intro Z g h hgh
  refine (isSeparator_def _).1 hsep g h (fun p => ?_)
  obtain ⟨a, ha⟩ := hsurj _ (p ≫ g)
  obtain ⟨b, hb⟩ := hsurj _ (p ≫ h)
  simp only at ha hb
  have e : (ε F ≫ F.map a) ≫ OMA.S_mo_268602.comparison F X Y =
      (ε F ≫ F.map b) ≫ OMA.S_mo_268602.comparison F X Y := by
    rw [ha, hb, Category.assoc, Category.assoc, hgh]
  rw [P14J6M268602.key, P14J6M268602.key] at e
  have e2 := MonoidalClosed.curry_injective e
  have e3 : F.map ((ρ_ X).inv ≫ MonoidalClosed.uncurry a) =
      F.map ((ρ_ X).inv ≫ MonoidalClosed.uncurry b) := (cancel_epi (ρ_ (F.obj X)).hom).1 e2
  have e4 := F.map_injective e3
  have e5 : MonoidalClosed.uncurry a = MonoidalClosed.uncurry b := (cancel_epi (ρ_ X).inv).1 e4
  have e6 := MonoidalClosed.uncurry_injective e5
  rw [← ha, ← hb, e6]
