import OMAStatements.S_mo_25418
import Mathlib

/-!
# Proof of mo-25418
-/

namespace OMA.P_mo_25418

open CategoryTheory CategoryTheory.Limits Preadditive

theorem solution_aux (C : Type*) [Category C] [Preadditive C] [IsIdempotentComplete C]
    {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) (hfg : f ≫ g = 𝟙 X) :
    ∃ (Z : C) (i : Z ⟶ Y), Nonempty (IsColimit (BinaryCofan.mk f i)) := by
  let p : Y ⟶ Y := 𝟙 Y - g ≫ f
  have hp : p ≫ p = p := by
    dsimp only [p]
    simp only [sub_comp, comp_sub, Category.id_comp, Category.comp_id, Category.assoc]
    rw [← Category.assoc f g f, hfg, Category.id_comp]
    abel
  obtain ⟨Z, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split Y p hp
  have hfr : f ≫ r = 0 := by
    calc f ≫ r = (f ≫ r) ≫ 𝟙 Z := (Category.comp_id _).symm
      _ = (f ≫ r) ≫ (i ≫ r) := by rw [hir]
      _ = f ≫ (r ≫ i) ≫ r := by simp only [Category.assoc]
      _ = f ≫ p ≫ r := by rw [hri]
      _ = (f - (f ≫ g) ≫ f) ≫ r := by
        dsimp only [p]
        simp only [comp_sub, sub_comp, Category.id_comp, Category.assoc]
      _ = (f - f) ≫ r := by rw [hfg, Category.id_comp]
      _ = 0 := by simp
  have hig : i ≫ g = 0 := by
    calc i ≫ g = 𝟙 Z ≫ (i ≫ g) := (Category.id_comp _).symm
      _ = (i ≫ r) ≫ (i ≫ g) := by rw [hir]
      _ = i ≫ (r ≫ i) ≫ g := by simp only [Category.assoc]
      _ = i ≫ p ≫ g := by rw [hri]
      _ = i ≫ (g - g ≫ (f ≫ g)) := by
        dsimp only [p]
        simp only [sub_comp, Category.id_comp, Category.assoc]
      _ = i ≫ (g - g) := by rw [hfg, Category.comp_id]
      _ = 0 := by simp
  refine ⟨Z, i, ⟨BinaryCofan.IsColimit.mk _ (fun {W} f₁ f₂ => g ≫ f₁ + r ≫ f₂) ?_ ?_ ?_⟩⟩
  · intro W f₁ f₂
    change f ≫ (g ≫ f₁ + r ≫ f₂) = f₁
    rw [comp_add, ← Category.assoc, hfg, ← Category.assoc, hfr, Category.id_comp, zero_comp,
      add_zero]
  · intro W f₁ f₂
    change i ≫ (g ≫ f₁ + r ≫ f₂) = f₂
    rw [comp_add, ← Category.assoc, hig, ← Category.assoc, hir, zero_comp, Category.id_comp,
      zero_add]
  · intro W f₁ f₂ m hm₁ hm₂
    let m' : Y ⟶ W := m
    have hm₁' : f ≫ m' = f₁ := hm₁
    have hm₂' : i ≫ m' = f₂ := hm₂
    have hsum : g ≫ f + r ≫ i = 𝟙 Y := by
      rw [hri]
      dsimp only [p]
      abel
    change m' = g ≫ f₁ + r ≫ f₂
    rw [← Category.id_comp m', ← hsum, add_comp, Category.assoc, Category.assoc, hm₁', hm₂']

end OMA.P_mo_25418

theorem OMA.solution : type_of% @OMA.S_mo_25418.main :=
  OMA.P_mo_25418.solution_aux
