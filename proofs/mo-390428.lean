import OMAStatements.S_mo_390428

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_390428.main := by
  rintro C _ _ X Y f ⟨i,hi⟩ a ha
  letI := hi
  apply (cancel_mono (i ≫ f)).mp
  rw [Category.id_comp]
  calc
    a ≫ i ≫ f =
        (ρ_ (𝟙_ C)).inv ≫ ((𝟙 (𝟙_ C)) ⊗ₘ a) ≫ (ρ_ (𝟙_ C)).hom ≫ i ≫ f := by
      rw [id_tensorHom, ← unitors_equal, leftUnitor_naturality_assoc, ← unitors_inv_equal]
      simp
    _ = i ≫ (ρ_ X).inv ≫ (f ⊗ₘ a) ≫ (ρ_ Y).hom := by
      have hh : ((𝟙 (𝟙_ C)) ⊗ₘ a) ≫ ((i ≫ f) ⊗ₘ 𝟙 (𝟙_ C)) =
          (i ⊗ₘ 𝟙 (𝟙_ C)) ≫ (f ⊗ₘ a) := by simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
      calc
        _ = (ρ_ (𝟙_ C)).inv ≫ (((𝟙 (𝟙_ C)) ⊗ₘ a) ≫ ((i ≫ f) ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ Y).hom := by
          simp only [Category.assoc, tensorHom_id, rightUnitor_naturality]
        _ = _ := by
          rw [hh, Category.assoc, tensorHom_id, ← rightUnitor_inv_naturality_assoc]
    _ = i ≫ f := by rw [ha]
