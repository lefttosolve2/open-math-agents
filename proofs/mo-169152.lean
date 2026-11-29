import OMAStatements.S_mo_169152
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_169152.main := by
  intro C _ A B Cobj X P f g xA xB pA pB hX hP σ χ h1 h2 h3 h4
  refine ⟨⟨σ, χ, ?_, ?_⟩, rfl, rfl⟩
  · apply hX.hom_ext
    · rw [Category.assoc, h3, h1, Category.id_comp]
    · rw [Category.assoc, h4, h2, Category.id_comp]
  · apply hP.hom_ext
    · rw [Category.assoc, h1, h3, Category.id_comp]
    · rw [Category.assoc, h2, h4, Category.id_comp]
