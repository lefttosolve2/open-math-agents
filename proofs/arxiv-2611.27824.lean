import OMAStatements.S_arxiv_2611_27824

/- Bracket bilinearity: ⁅H, c • E i⁆ = c • λ_i • E (i+1) and prod_range_succ; ⁅a • E i, b • E j⁆ = a • b • 0; a product of nonzero factors is nonzero. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27824.main := by
  intro K _ L _ _ H E lam hH hE
  refine ⟨fun i => ?_, fun i j => ?_, fun hl i => Finset.prod_ne_zero_iff.mpr fun k _ => hl k⟩
  · rw [lie_smul, hH, smul_smul, Finset.prod_range_succ]
  · rw [smul_lie, lie_smul, hE, smul_zero, smul_zero]
