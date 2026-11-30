import OMAStatements.S_mo_361098

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_361098.main := by
  rintro ⟨C, instC, T₁, T₂, σ, X, Y, f, hf, hnot⟩
  apply hnot
  unfold OMA.S_mo_361098.Thunkable at hf ⊢
  have hfpost : ∀ {Z : C} (h : T₁.obj (T₁.obj Y) ⟶ Z),
      f ≫ T₁.map (T₁.η.app Y) ≫ h = T₁.η.app X ≫ T₁.map f ≫ h := by
    intro Z h
    calc
      f ≫ T₁.map (T₁.η.app Y) ≫ h = (f ≫ T₁.map (T₁.η.app Y)) ≫ h :=
        (Category.assoc f (T₁.map (T₁.η.app Y)) h).symm
      _ = (T₁.η.app X ≫ T₁.map f) ≫ h := by
        rw [hf]
      _ = T₁.η.app X ≫ T₁.map f ≫ h := Category.assoc _ _ _
  have hηmap : T₂.map (T₂.η.app Y) = T₂.map (T₁.η.app Y) ≫ T₂.map (σ.app Y) := by
    calc
      T₂.map (T₂.η.app Y) = T₂.map (T₁.η.app Y ≫ σ.app Y) := by
        rw [σ.app_η Y]
      _ = T₂.map (T₁.η.app Y) ≫ T₂.map (σ.app Y) := T₂.map_comp _ _
  have hnatη : T₁.map (T₁.η.app Y) ≫ σ.app (T₁.obj Y) ≫ T₂.map (σ.app Y) =
      σ.app Y ≫ T₂.map (T₁.η.app Y) ≫ T₂.map (σ.app Y) := by
    exact σ.naturality_assoc (T₁.η.app Y) (T₂.map (σ.app Y))
  calc
    (f ≫ σ.app Y) ≫ T₂.map (T₂.η.app Y)
        = f ≫ σ.app Y ≫ T₂.map (T₂.η.app Y) := Category.assoc _ _ _
    _ = f ≫ σ.app Y ≫ T₂.map (T₁.η.app Y) ≫ T₂.map (σ.app Y) := by
      rw [hηmap]
    _ = f ≫ T₁.map (T₁.η.app Y) ≫ σ.app (T₁.obj Y) ≫ T₂.map (σ.app Y) := by
      rw [← hnatη]
    _ = T₁.η.app X ≫ T₁.map f ≫ σ.app (T₁.obj Y) ≫ T₂.map (σ.app Y) := by
      rw [hfpost]
    _ = T₁.η.app X ≫ σ.app X ≫ T₂.map f ≫ T₂.map (σ.app Y) := by
      rw [σ.naturality_assoc f (T₂.map (σ.app Y))]
    _ = T₂.η.app X ≫ T₂.map f ≫ T₂.map (σ.app Y) := by
      rw [σ.app_η_assoc X (T₂.map f ≫ T₂.map (σ.app Y))]
    _ = T₂.η.app X ≫ T₂.map (f ≫ σ.app Y) := by
      rw [← T₂.map_comp f (σ.app Y)]
