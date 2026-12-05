import OMAStatements.S_mo_124827
import Mathlib
open CategoryTheory Opposite
universe u v
namespace OMA.S_mo_124827
variable {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
theorem universal_to_hom (F : A ⥤ B ⥤ C) (R : Aᵒᵖ ⥤ C ⥤ B)
    (H : Universal F R) : HomAdjunction F R := by
  classical
  obtain ⟨e, he, hc, ha⟩ := H
  let E : ∀ a b c, ((F.obj a).obj b ⟶ c) ≃ (b ⟶ (R.obj (op a)).obj c) := fun a b c =>
    (Equiv.ofBijective (fun k : b ⟶ (R.obj (op a)).obj c => (F.obj a).map k ≫ e a c)
      ⟨fun k l h => (he a c b _).unique (by rfl) h.symm,
       fun h => ExistsUnique.exists (he a c b h)⟩).symm
  have eval (a : A) (b : B) (c : C) (h : (F.obj a).obj b ⟶ c) :
      (F.obj a).map (E a b c h) ≫ e a c = h := (E a b c).symm_apply_apply h
  have inj (a : A) (b : B) (c : C) (k l : b ⟶ (R.obj (op a)).obj c)
      (h : (F.obj a).map k ≫ e a c = (F.obj a).map l ≫ e a c) : k = l :=
    (he a c b _).unique h rfl
  refine ⟨E, ?_, ?_, ?_⟩
  · intro a b b' c k h
    apply inj a b' c
    simp only [eval, Functor.map_comp, Category.assoc]
  · intro a b c c' g h
    apply inj a b c'
    simp only [eval, Functor.map_comp, Category.assoc]
    rw [hc, ← Category.assoc, eval]
  · intro a a' f b c h
    apply inj a b c
    simp only [eval, Functor.map_comp, Category.assoc]
    rw [← ha, ← Category.assoc, (F.map f).naturality, Category.assoc, eval]
theorem hom_to_universal (F : A ⥤ B ⥤ C) (R : Aᵒᵖ ⥤ C ⥤ B)
    (H : HomAdjunction F R) : Universal F R := by
  classical
  obtain ⟨E, hb, hc, ha⟩ := H
  let e := fun a c => (E a ((R.obj (op a)).obj c) c).symm (𝟙 _)
  have ee (a : A) (c : C) : E a _ c (e a c) = 𝟙 _ := Equiv.apply_symm_apply _ _
  have ev (a : A) (b : B) (c : C) (k : b ⟶ (R.obj (op a)).obj c) :
      E a b c ((F.obj a).map k ≫ e a c) = k := by rw [hb, ee, Category.comp_id]
  refine ⟨e, ?_, ?_, ?_⟩
  · intro a c b h
    refine ⟨E a b c h, ?_, ?_⟩
    · apply (E a b c).injective
      exact ev a b c _
    · intro k hk
      rw [← ev a b c k, hk]
  · intro a c c' g
    apply (E a _ c').injective
    rw [ev, hc, ee, Category.id_comp]
  · intro a a' f c
    apply (E a _ c).injective
    rw [ha, ev, ee, Category.id_comp]
end OMA.S_mo_124827
theorem OMA.solution : type_of% @OMA.S_mo_124827.main := by
  intro A B C _ _ _ F R
  exact ⟨OMA.S_mo_124827.universal_to_hom F R, OMA.S_mo_124827.hom_to_universal F R⟩
