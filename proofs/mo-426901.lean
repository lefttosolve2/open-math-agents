import OMAStatements.S_mo_426901
import Mathlib

/-!
In a preadditive category, if `g ≫ coprod.desc i j = 0`, write `g = h₁ ≫ inl + h₂ ≫ inr` using the
maps `coprod.desc (𝟙 A) 0` and `coprod.desc 0 (𝟙 B)`. Then `h₁ ≫ i = (-h₂) ≫ j`, so `h₁` and `-h₂`
factor through the pullback, which is initial; every map out of an initial object is zero, so
`h₁ = h₂ = 0` and `g = 0`.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_426901

universe v u

theorem final :
    ∀ (C : Type u) [Category.{v} C] [Preadditive C]
      (A B X : C) (i : A ⟶ X) (j : B ⟶ X) [Mono i] [Mono j]
      [HasPullback i j] [HasBinaryCoproduct A B],
      IsInitial (pullback i j) → Mono (coprod.desc i j) := by
  intro C _ _ A B X i j _ _ _ _ hI
  rw [Preadditive.mono_iff_cancel_zero]
  intro Z g hg
  set p1 : A ⨿ B ⟶ A := coprod.desc (𝟙 A) 0
  set p2 : A ⨿ B ⟶ B := coprod.desc 0 (𝟙 B)
  have hid : 𝟙 (A ⨿ B) = p1 ≫ coprod.inl + p2 ≫ coprod.inr := by
    ext
    · rw [Category.comp_id, Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
      simp only [p1, p2, coprod.inl_desc, Category.id_comp, zero_comp, add_zero]
    · rw [Category.comp_id, Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
      simp only [p1, p2, coprod.inr_desc, Category.id_comp, zero_comp, zero_add]
  have hdec : g = (g ≫ p1) ≫ coprod.inl + (g ≫ p2) ≫ coprod.inr := by
    conv_lhs => rw [← Category.comp_id g, hid]
    simp [Preadditive.comp_add]
  have hsum : (g ≫ p1) ≫ i + (g ≫ p2) ≫ j = 0 := by
    have := hg
    rw [hdec, Preadditive.add_comp, Category.assoc, Category.assoc, coprod.inl_desc,
      Category.assoc, Category.assoc, coprod.inr_desc] at this
    simpa only [Category.assoc] using this
  have hsq : (g ≫ p1) ≫ i = (-(g ≫ p2)) ≫ j := by
    rw [Preadditive.neg_comp]
    exact eq_neg_of_add_eq_zero_left hsum
  have hfst : (pullback.fst i j : pullback i j ⟶ A) = 0 := hI.hom_ext _ _
  have hsnd : (pullback.snd i j : pullback i j ⟶ B) = 0 := hI.hom_ext _ _
  have h1 : g ≫ p1 = 0 := by
    have := pullback.lift_fst (g ≫ p1) (-(g ≫ p2)) hsq
    rw [← this, hfst, Limits.comp_zero]
  have h2 : g ≫ p2 = 0 := by
    have := pullback.lift_snd (g ≫ p1) (-(g ≫ p2)) hsq
    rw [hsnd, Limits.comp_zero] at this
    exact neg_eq_zero.1 this.symm
  rw [hdec, h1, h2]
  simp

end OMA.P_mo_426901

theorem OMA.solution : type_of% @OMA.S_mo_426901.main :=
  OMA.P_mo_426901.final
