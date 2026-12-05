import OMAStatements.S_mo_390428
import Mathlib

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_390428.main := by
  intro C _ _ X Y f hi a h
  obtain ⟨i, inst⟩ := hi
  apply (cancel_mono (i ≫ f)).1
  simp only [Category.id_comp]
  conv_rhs => rw [← h]
  rw [rightUnitor_inv_naturality_assoc, MonoidalCategory.tensorHom_def, Category.assoc (f ▷ _), ← comp_whiskerRight_assoc, ← whisker_exchange_assoc, ← unitors_inv_equal, ← leftUnitor_inv_naturality_assoc, rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]
