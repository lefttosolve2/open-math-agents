import OMAStatements.S_arxiv_2610_34398

open CategoryTheory OMA.S_arxiv_2610_34398

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34398.main := by
  intro k R _ _ _ _ T T₀ _ g hg
  refine ⟨⟨T₀, hg.1, 𝟙 T₀, inferInstance⟩, ?_⟩
  rintro X ⟨Y, hY, p, hp⟩ h
  have hp_surj : Function.Surjective p := (ModuleCat.epi_iff_surjective p).mp hp
  obtain ⟨y, hy⟩ := hp_surj (h (1 : R))
  let h' : ModuleCat.of R R ⟶ Y := ModuleCat.ofHom (LinearMap.toSpanSingleton R Y y)
  have hh'p : h' ≫ p = h := by
    ext
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, h',
      ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul]
    exact hy
  obtain ⟨v', hv'⟩ := hg.2 Y hY h'
  refine ⟨v' ≫ p, ?_⟩
  rw [← Category.assoc, hv', hh'p]
