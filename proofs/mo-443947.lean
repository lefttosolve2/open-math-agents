import OMAStatements.S_mo_443947

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_443947.main := by
  intro I J _ _ f F
  refine ⟨⟨?_⟩, fun j => ⟨?_⟩⟩
  · let adj := f.op.ranAdjunction (Type _)
    let T : CostructuredArrow (OMA.S_mo_443947.fstar f) F :=
      CostructuredArrow.mk (f.op.ranCounit.app F)
    have key : ∀ X : CostructuredArrow (OMA.S_mo_443947.fstar f) F,
        ∃ h : X ⟶ T, h.left = adj.homEquiv X.left F X.hom := by
      intro X
      refine ⟨CostructuredArrow.homMk (adj.homEquiv X.left F X.hom) ?_, rfl⟩
      have := adj.homEquiv_counit (g := adj.homEquiv X.left F X.hom)
      rw [Equiv.symm_apply_apply] at this
      exact this.symm
    have hT : (OMA.S_mo_443947.ranCocone f F).ι.app T = 𝟙 _ := by
      have := adj.homEquiv_counit (g := 𝟙 (f.op.ran.obj F))
      simp only [CategoryTheory.Functor.map_id, Category.id_comp] at this
      change adj.homEquiv _ F (f.op.ranCounit.app F) = _
      rw [← Functor.ranAdjunction_counit] at *
      rw [← this]
      simp
      rfl
    refine
      { desc := fun s => s.ι.app T
        fac := fun s X => ?_
        uniq := fun s m hm => ?_ }
    · obtain ⟨h, hh⟩ := key X
      have := s.w h
      have this' : h.left ≫ s.ι.app T = s.ι.app X := by
        exact this
      refine Eq.trans ?_ this'
      change adj.homEquiv X.left F X.hom ≫ _ = h.left ≫ _
      rw [hh]
    · have := hm T
      rw [hT] at this
      exact (Category.id_comp m).symm.trans this
  · exact Functor.isPointwiseRightKanExtensionRanCounit f.op F j
