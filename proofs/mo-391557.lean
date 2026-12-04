import OMAStatements.S_mo_391557
import Mathlib
open CategoryTheory CategoryTheory.Limits
open Preadditive
private noncomputable def shear {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] {X Z : C} (t : Z ⟶ X) : X ⊞ Z ≅ X ⊞ Z where
  hom := 𝟙 _ + biprod.snd ≫ t ≫ biprod.inl
  inv := 𝟙 _ - biprod.snd ≫ t ≫ biprod.inl
  hom_inv_id := by simp [add_comp, comp_sub, Category.assoc]
  inv_hom_id := by simp [sub_comp, comp_add, Category.assoc]

theorem OMA.solution : type_of% @OMA.S_mo_391557.main := by
  intro C _ _ _ X h Y Z ⟨e⟩
  let a := biprod.inl ≫ e.hom ≫ biprod.fst (X := X) (Y := Z)
  let p := biprod.inl ≫ e.inv ≫ biprod.fst (X := X) (Y := Y)
  let c := biprod.inl ≫ e.hom ≫ biprod.snd (X := X) (Y := Z)
  let d := biprod.inr ≫ e.inv ≫ biprod.fst (X := X) (Y := Y)
  have H : a ≫ p + c ≫ d = 𝟙 X := by
    dsimp [a,p,c,d]
    simp only [Category.assoc]
    simp only [← comp_add]
    rw [← Category.assoc biprod.fst biprod.inl, ← Category.assoc biprod.snd biprod.inr, ← add_comp, biprod.total]
    simp
  obtain ⟨q,hq⟩ := h a p (c ≫ d) H
  let f := e ≪≫ shear (d ≫ q)
  have E : biprod.inl ≫ f.hom ≫ biprod.fst = a + (c ≫ d) ≫ q := by
    simp [f,shear,a,c,comp_add,add_comp,Category.assoc]
  haveI : IsIso (biprod.inl ≫ f.hom ≫ biprod.fst) := E.symm ▸ hq
  exact ⟨Biprod.isoElim f⟩
