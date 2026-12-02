import OMAStatements.S_mo_268602
import Mathlib

namespace OMA.P_mo_268602

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal
open OMA.S_mo_268602

universe uC uD vC vD

private lemma uncurry_point_comp {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (F : C ⥤ D) [F.Monoidal] (X Y : C) (p : 𝟙_ C ⟶ (ihom X).obj Y) :
    MonoidalClosed.uncurry ((ε F ≫ F.map p) ≫ comparison F X Y) =
      (ρ_ (F.obj X)).hom ≫ F.map (ρ_ X).inv ≫ F.map (MonoidalClosed.uncurry p) := by
  unfold comparison
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  rw [whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc (F.obj X ◁ F.map p), μ_natural_right]
  rw [← Category.assoc, ← Category.assoc]
  have hru : (F.obj X ◁ ε F) ≫ μ F X (𝟙_ C) = (ρ_ (F.obj X)).hom ≫ F.map (ρ_ X).inv := by
    rw [right_unitality F X, Category.assoc, Category.assoc,
      ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]
  rw [hru, Category.assoc, Category.assoc, ← F.map_comp]
  rfl

end OMA.P_mo_268602

theorem OMA.solution : type_of% @OMA.S_mo_268602.main := by
  intro C D _ _ _ _ _ _ F _ _ hsep hsurj X Y
  constructor
  intro Z f g hfg
  refine hsep f g fun W hW z => ?_
  cases hW
  obtain ⟨p, hp⟩ := hsurj ((ihom X).obj Y) (z ≫ f)
  obtain ⟨q, hq⟩ := hsurj ((ihom X).obj Y) (z ≫ g)
  dsimp only at hp hq
  rw [← hp, ← hq]
  have heq : (ε F ≫ F.map p) ≫ OMA.S_mo_268602.comparison F X Y =
      (ε F ≫ F.map q) ≫ OMA.S_mo_268602.comparison F X Y := by
    rw [hp, hq, Category.assoc, Category.assoc, hfg]
  have hun := congrArg MonoidalClosed.uncurry heq
  rw [OMA.P_mo_268602.uncurry_point_comp, OMA.P_mo_268602.uncurry_point_comp] at hun
  have hF : F.map (MonoidalClosed.uncurry p) = F.map (MonoidalClosed.uncurry q) :=
    (cancel_epi (F.map (ρ_ X).inv)).mp ((cancel_epi (ρ_ (F.obj X)).hom).mp hun)
  have hupq : MonoidalClosed.uncurry p = MonoidalClosed.uncurry q := F.map_injective hF
  have hpq : p = q := by
    simpa [MonoidalClosed.curry_uncurry] using congrArg MonoidalClosed.curry hupq
  rw [hpq]
