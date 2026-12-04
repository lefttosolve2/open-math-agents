import OMAStatements.S_arxiv_2212_11995

open Filter Topology OMA.S_arxiv_2212_11995

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11995.main := by
  intro W _ _ _ d _ P Q hP a
  constructor
  · intro ha
    refine ⟨fun n => (P n).val.starProjection a, fun n => Submodule.starProjection_apply_mem _ a, ?_⟩
    have hQa : Q.val.starProjection a = a := (Submodule.starProjection_eq_self_iff).mpr ha
    have hlim : Tendsto (fun n => (P n).val.starProjection a) atTop
        (nhds (Q.val.starProjection a)) :=
      ((ContinuousLinearMap.apply ℂ W a).continuous.tendsto _).comp hP
    rwa [hQa] at hlim
  · rintro ⟨x, hx, hxa⟩
    have hproj_eq : ∀ n, (P n).val.starProjection (x n) = x n := fun n =>
      (Submodule.starProjection_eq_self_iff).mpr (hx n)
    have hcont : Continuous (fun p : (W →L[ℂ] W) × W => p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    have hlim : Tendsto (fun n => (P n).val.starProjection (x n)) atTop
        (nhds (Q.val.starProjection a)) :=
      (hcont.tendsto (Q.val.starProjection, a)).comp (hP.prodMk_nhds hxa)
    simp_rw [hproj_eq] at hlim
    have heq : Q.val.starProjection a = a := tendsto_nhds_unique hlim hxa
    exact (Submodule.starProjection_eq_self_iff).mp heq
