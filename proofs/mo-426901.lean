import OMAStatements.S_mo_426901
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_426901.main := by
  intro C _ _ A B X i j _ _ _ _ hI
  have hz : ∀ {Y : C} (f : pullback i j ⟶ Y), f = 0 := fun f => hI.hom_ext _ _
  apply Preadditive.mono_of_cancel_zero
  intro Z g hg
  have hid : (coprod.desc (𝟙 A) 0 ≫ coprod.inl + coprod.desc 0 (𝟙 B) ≫ coprod.inr : A ⨿ B ⟶ A ⨿ B) = 𝟙 _ := by
    apply coprod.hom_ext <;>
      simp only [Preadditive.comp_add, ← Category.assoc, coprod.inl_desc, coprod.inr_desc,
        Category.id_comp, zero_comp, add_zero, zero_add, Category.comp_id]
  obtain ⟨g1, hg1⟩ : ∃ g1, g1 = g ≫ coprod.desc (𝟙 A) 0 := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2, g2 = g ≫ coprod.desc 0 (𝟙 B) := ⟨_, rfl⟩
  have hsum : g = g1 ≫ coprod.inl + g2 ≫ coprod.inr := by
    rw [hg1, hg2, Category.assoc, Category.assoc, ← Preadditive.comp_add, hid, Category.comp_id]
  have h0 : g1 ≫ i + g2 ≫ j = 0 := by
    rw [hsum, Preadditive.add_comp, Category.assoc, Category.assoc, coprod.inl_desc,
      coprod.inr_desc] at hg
    exact hg
  have hcomm : g1 ≫ i = (-g2) ≫ j := by
    rw [Preadditive.neg_comp]; exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨h, hf, hs⟩ : ∃ h : Z ⟶ pullback i j, h ≫ pullback.fst i j = g1 ∧ h ≫ pullback.snd i j = -g2 :=
    ⟨_, pullback.lift_fst _ _ hcomm, pullback.lift_snd _ _ hcomm⟩
  rw [hz (pullback.fst i j), comp_zero] at hf
  rw [hz (pullback.snd i j), comp_zero] at hs
  have e2 : g2 = 0 := neg_eq_zero.mp hs.symm
  rw [hsum, ← hf, e2, zero_comp, zero_comp, add_zero]
