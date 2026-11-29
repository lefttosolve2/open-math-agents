import OMAStatements.S_mo_25418
import Mathlib

/-!
# Splitting a Split Monomorphism in an Idempotent-Complete Preadditive Category

Given a split monomorphism `f : X ⟶ Y` with retraction `g : Y ⟶ X` (`f ≫ g = 𝟙 X`) in an
idempotent-complete preadditive category, the complementary idempotent `e = 𝟙 Y - g ≫ f`
splits through an object `Z` with `i : Z ⟶ Y` and `p : Y ⟶ Z` satisfying `i ≫ p = 𝟙 Z` and
`p ≫ i = e`. Together `f` and `i` form a coproduct cocone for `X` and `Z` with vertex `Y`.
-/

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_25418.main := by
  intro C _ _ _ X Y f g hfg
  let e : Y ⟶ Y := 𝟙 Y - g ≫ f
  have he : e ≫ e = e := by
    simp only [e, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc]
    rw [← Category.assoc f g f, hfg, Category.id_comp]
    abel
  obtain ⟨Z, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split Y e he
  have hfe : f ≫ e = 0 := by
    simp only [e, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hfg, Category.id_comp,
      sub_self]
  have hfp : f ≫ p = 0 := by
    calc
      f ≫ p = f ≫ (p ≫ 𝟙 Z) := by rw [Category.comp_id]
      _ = f ≫ (p ≫ (i ≫ p)) := by rw [hip]
      _ = (f ≫ (p ≫ i)) ≫ p := by simp only [Category.assoc]
      _ = (f ≫ e) ≫ p := by rw [hpi]
      _ = 0 := by rw [hfe, zero_comp]
  have heg : e ≫ g = 0 := by
    simp only [e, Preadditive.sub_comp, Category.id_comp, Category.assoc, hfg, Category.comp_id,
      sub_self]
  have hig : i ≫ g = 0 := by
    calc
      i ≫ g = (𝟙 Z ≫ i) ≫ g := by rw [Category.id_comp]
      _ = ((i ≫ p) ≫ i) ≫ g := by rw [hip]
      _ = i ≫ ((p ≫ i) ≫ g) := by simp only [Category.assoc]
      _ = i ≫ (e ≫ g) := by rw [hpi]
      _ = 0 := by rw [heg, comp_zero]
  have hsum : g ≫ f + p ≫ i = 𝟙 Y := by
    rw [hpi]
    simp only [e, add_sub_cancel]
  refine ⟨Z, i, ⟨BinaryCofan.IsColimit.mk (BinaryCofan.mk f i)
    (fun {T} u v => g ≫ u + p ≫ v) ?_ ?_ ?_⟩⟩
  · intro T u v
    dsimp [BinaryCofan.mk]
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hfg, hfp, Category.id_comp,
      zero_comp, add_zero]
  · intro T u v
    dsimp [BinaryCofan.mk]
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hig, hip, Category.id_comp,
      zero_comp, zero_add]
  · intro T u v m hm₁ hm₂
    dsimp [BinaryCofan.mk] at m hm₁ hm₂ ⊢
    calc
      m = 𝟙 Y ≫ m := (Category.id_comp m).symm
      _ = (g ≫ f + p ≫ i) ≫ m := by rw [hsum]
      _ = g ≫ (f ≫ m) + p ≫ (i ≫ m) := by simp only [Preadditive.add_comp, Category.assoc]
      _ = g ≫ u + p ≫ v := by rw [hm₁, hm₂]
