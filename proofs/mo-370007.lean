import OMAStatements.S_mo_370007

open OMA.S_mo_370007 in
theorem OMA.solution : type_of% @OMA.S_mo_370007.main := by
  have hle : ∀ (A B : Space) (f : Map A B),
      relations A ≤ (relations B).comap
        (Finsupp.lmapDomain ℝ ℝ (fun g : Gen A => (⟨push f g.1, g.2⟩ : Gen B))) := by
    intro A B f
    have hg : ∀ (p : Plot A) v,
        Finsupp.lmapDomain ℝ ℝ (fun g : Gen A => (⟨push f g.1, g.2⟩ : Gen B)) (gen p v)
          = gen (push f p) v := by
      intro p v
      simp only [gen, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    unfold relations
    rw [Submodule.span_le]
    intro x hx
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    cases hx with
    | add p v w =>
      simp only [map_sub, hg]
      exact Submodule.subset_span (OMA.S_mo_370007.Rel.add (push f p) v w)
    | scale p r v =>
      simp only [map_sub, map_smul, hg]
      exact Submodule.subset_span (OMA.S_mo_370007.Rel.scale (push f p) r v)
    | change p q h sm hz maps triangle v =>
      simp only [map_sub, hg]
      exact Submodule.subset_span (OMA.S_mo_370007.Rel.change (push f p) (push f q) h sm hz maps
        (fun z => congrArg f.f (triangle z)) v)
  refine ⟨fun A B f => (relations A).mapQ (relations B)
      (Finsupp.lmapDomain ℝ ℝ (fun g : Gen A => (⟨push f g.1, g.2⟩ : Gen B))) (hle A B f),
      ?_, ?_, ?_⟩
  · intro A B f p v
    simp only [inc, Submodule.mkQ_apply, Submodule.mapQ_apply, gen, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
  · intro A
    apply Submodule.linearMap_qext
    apply Finsupp.lhom_ext
    intro g r
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, LinearMap.id_apply]
    rfl
  · intro A B C f g
    apply Submodule.linearMap_qext
    apply Finsupp.lhom_ext
    intro x r
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
