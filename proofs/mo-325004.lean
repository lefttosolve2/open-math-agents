import OMAStatements.S_mo_325004

open CategoryTheory AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_325004.main := by
  intro k _ X Y Z sY sZ _ _ _ _ _ _ _ _ _ g hg f _ _ _ hfin
  have : IsSeparated (g ≫ sZ) := by rw [hg]; infer_instance
  have : IsSeparated g := IsSeparated.of_comp g sZ
  have : IsFinite f := IsFinite.of_comp f g
  have hcl : IsClosedMap f := f.isClosedMap
  have hop : IsOpenMap f := f.isOpenEmbedding.isOpenMap
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  have hclopen : IsClopen (Set.range f) := ⟨hcl.isClosed_range, hop.isOpen_range⟩
  have hne : (Set.range f).Nonempty := Set.range_nonempty _
  have huniv := hclopen.eq_univ hne
  apply TopologicalSpace.Opens.ext
  rw [Scheme.Hom.coe_opensRange, TopologicalSpace.Opens.coe_top]; exact huniv
