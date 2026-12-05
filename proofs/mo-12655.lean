import OMAStatements.S_mo_12655
open CategoryTheory OMA.S_mo_12655

theorem OMA.solution : type_of% @OMA.S_mo_12655.main := by
  intro A _ B _ F L R adjL adjR D M D' M' ep' ei' dc mc fd fm ld rm hEpi hMono
  have hLProj Y (hy : IsProjective D' Y) : IsProjective D (L.obj Y) := by
    intro X Z f hf g
    obtain ⟨s, hs⟩ := hy (F.map f) (fd f hf) (adjL.homEquiv Y Z g)
    refine ⟨(adjL.homEquiv Y X).symm s, (adjL.homEquiv Y Z).injective ?_⟩
    rw [adjL.homEquiv_naturality_right, Equiv.apply_symm_apply, hs]
  have hRInj Y (hy : IsInjective M' Y) : IsInjective M (R.obj Y) := by
    intro X Z f hf g
    obtain ⟨r, hr⟩ := hy (F.map f) (fm f hf) ((adjR.homEquiv X Y).symm g)
    refine ⟨adjR.homEquiv Z Y r, (adjR.homEquiv X Y).symm.injective ?_⟩
    rw [adjR.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, hr]
  have cover (X : A) : ∃ Y, IsProjective D' Y ∧ ∃ e : L.obj Y ⟶ X, D e := by
    obtain ⟨Y, hy, f, hf⟩ := ep' (F.obj X)
    exact ⟨Y, hy, L.map f ≫ adjL.counit.app X, dc _ _ (ld _ hf) (hEpi X)⟩
  have hull (X : A) : ∃ Y, IsInjective M' Y ∧ ∃ i : X ⟶ R.obj Y, M i := by
    obtain ⟨Y, hy, f, hf⟩ := ei' (F.obj X)
    exact ⟨Y, hy, adjR.unit.app X ≫ R.map f, mc _ _ (hMono X) (rm _ hf)⟩
  have hp (X : A) : IsProjective D X ↔ RetractClosure L (IsProjective D') X := by
    refine ⟨fun hX => ?_, ?_⟩
    · obtain ⟨Y, hy, e, he⟩ := cover X
      exact ⟨Y, hy, _, e, (hX e he (𝟙 X)).choose_spec⟩
    · rintro ⟨Y, hy, i, r, hir⟩ U V f hf g
      obtain ⟨h, hh⟩ := hLProj Y hy f hf (r ≫ g)
      exact ⟨i ≫ h, by rw [Category.assoc, hh, ← Category.assoc, hir, Category.id_comp]⟩
  have hi (X : A) : IsInjective M X ↔ RetractClosure R (IsInjective M') X := by
    refine ⟨fun hX => ?_, ?_⟩
    · obtain ⟨Y, hy, i, he⟩ := hull X
      exact ⟨Y, hy, i, _, (hX i he (𝟙 X)).choose_spec⟩
    · rintro ⟨Y, hy, i, r, hir⟩ U V f hf g
      obtain ⟨h, hh⟩ := hRInj Y hy f hf (g ≫ i)
      exact ⟨h ≫ r, by rw [← Category.assoc, hh, Category.assoc, hir, Category.comp_id]⟩
  have ep : EnoughProjectives D := fun X => let ⟨Y, hy, e⟩ := cover X; ⟨_, hLProj Y hy, e⟩
  have ei : EnoughInjectives M := fun X => let ⟨Y, hy, i⟩ := hull X; ⟨_, hRInj Y hy, i⟩
  exact ⟨ep, ei, hp, hi, fun h X => (hp X).symm.trans ((h.2.2 X).trans (hi X)),
    fun h => ⟨ep, ei, fun X => (hp X).trans ((h X).trans (hi X).symm)⟩⟩
