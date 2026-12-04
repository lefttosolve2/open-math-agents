import OMAStatements.S_arxiv_2011_11077

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11077.main := by
  intro R W _ _ _ B V
  simp only
  constructor
  · refine ⟨Submodule.mapQ _ _ V.subtype le_rfl, ?_⟩
    intro a b hab
    induction a using Submodule.Quotient.induction_on with
    | H x =>
    induction b using Submodule.Quotient.induction_on with
    | H y =>
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq] at hab
    rw [Submodule.Quotient.eq, Submodule.mem_comap, map_sub]
    exact hab
  · have hle : (LinearMap.ker B).comap V.subtype ≤ LinearMap.ker (B.compl₁₂ V.subtype V.subtype) := by
      intro v hv
      rw [Submodule.mem_comap, LinearMap.mem_ker] at hv
      rw [LinearMap.mem_ker]
      ext w
      have := congrArg (fun φ => φ w) hv
      simpa using this
    refine ⟨Submodule.mapQ _ _ LinearMap.id hle, ?_⟩
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H y => exact ⟨Submodule.Quotient.mk y, by simp⟩
