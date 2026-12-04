import OMAStatements.S_arxiv_2610_34398

open CategoryTheory OMA.S_arxiv_2610_34398

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34398.main := by
  intro k R _ _ _ _ T T₀ _ g hg
  rcases hg with ⟨hT₀, factor⟩
  refine ⟨⟨T₀, hT₀, 𝟙 T₀, inferInstance⟩, ?_⟩
  intro X hX h
  rcases hX with ⟨Y, hY, p, hp⟩
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective p).mp hp (h (1 : R))
  let lift : ModuleCat.of R R ⟶ Y := ModuleCat.ofHom (LinearMap.toSpanSingleton R Y y)
  have hlift : lift ≫ p = h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change p.hom (r • y) = h.hom r
    calc
      p.hom (r • y) = r • p.hom y := p.hom.map_smul r y
      _ = r • h.hom (1 : R) := congrArg (r • ·) hy
      _ = h.hom r := by
        simpa only [smul_eq_mul, mul_one] using (h.hom.map_smul r (1 : R)).symm
  obtain ⟨v, hv⟩ := factor Y hY lift
  exact ⟨v ≫ p, by rw [← Category.assoc, hv, hlift]⟩
