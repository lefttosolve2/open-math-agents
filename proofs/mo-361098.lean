import OMAStatements.S_mo_361098
open CategoryTheory OMA.S_mo_361098

theorem OMA.solution : type_of% @OMA.S_mo_361098.main := by
  rintro ⟨C, inst, T₁, T₂, σ, X, Y, f, hf, hn⟩
  letI := inst
  apply hn
  unfold Thunkable at hf ⊢
  calc
    (f ≫ σ.app Y) ≫ T₂.map (T₂.η.app Y) =
        f ≫ T₁.map (T₁.η.app Y) ≫ σ.app (T₁.obj Y) ≫ T₂.map (σ.app Y) := by
      rw [← σ.app_η Y, Functor.map_comp]
      simp only [Category.assoc, σ.toNatTrans.naturality_assoc]
    _ = T₁.η.app X ≫ T₁.map f ≫ σ.app (T₁.obj Y) ≫ T₂.map (σ.app Y) := by
      simp only [← Category.assoc, hf]
    _ = T₂.η.app X ≫ T₂.map (f ≫ σ.app Y) := by
      rw [Functor.map_comp, ← σ.app_η X]
      simp only [Category.assoc, σ.toNatTrans.naturality_assoc]
