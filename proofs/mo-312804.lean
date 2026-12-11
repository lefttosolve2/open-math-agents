import OMAStatements.S_mo_312804

open OMA.S_mo_312804 CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_312804.main := by
  intro C _ _ _
  constructor
  · refine ⟨fun X => ⟨⟨Under.homMk X.hom (by simp)⟩, fun f => ?_⟩,
      fun X => ⟨⟨Under.homMk (terminal.from X.right) (by apply terminal.hom_ext)⟩, fun f => ?_⟩⟩
    · ext; simpa using f.w
    · ext; apply terminal.hom_ext
  · refine ⟨fun X => {
      toFun := fun u => coprod.inr ≫ u.right
      invFun := fun g => Under.homMk (coprod.desc X.hom g) (coprod.inl_desc _ _)
      left_inv := fun u => by
        ext
        apply coprod.hom_ext
        · change coprod.inl ≫ coprod.desc X.hom (coprod.inr ≫ u.right) = coprod.inl ≫ u.right
          rw [coprod.inl_desc]
          simpa [pointedSphere] using u.w.symm
        · change coprod.inr ≫ coprod.desc X.hom (coprod.inr ≫ u.right) = coprod.inr ≫ u.right
          rw [coprod.inr_desc]
      right_inv := fun g => by
        change coprod.inr ≫ coprod.desc X.hom g = g
        rw [coprod.inr_desc]
    }, ?_⟩
    intro X Y f u
    simp [Category.assoc]
