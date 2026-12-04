import OMAStatements.S_arxiv_2212_11995

namespace OMA.P_arxiv_2212_11995

open OMA.S_arxiv_2212_11995 Filter Topology

theorem solution : ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {d : ℕ} (_hd : 1 ≤ d)
    (P : ℕ → Plane d W) (Q : Plane d W)
    (hP : Tendsto (fun n => (P n).val.starProjection) atTop (𝓝 Q.val.starProjection))
    (a : W),
    a ∈ Q.val ↔ ∃ x : ℕ → W, (∀ n, x n ∈ (P n).val) ∧ Tendsto x atTop (𝓝 a) := by
  intro W _ _ _ d _ P Q hP a
  constructor
  · intro haQ
    refine ⟨fun n => (P n).val.starProjection a,
      fun n => Submodule.starProjection_apply_mem _ a, ?_⟩
    have heval : Tendsto (fun n => (P n).val.starProjection a) atTop (𝓝 (Q.val.starProjection a)) :=
      (ContinuousLinearMap.apply ℂ W a).continuous.continuousAt.tendsto.comp hP
    rwa [Submodule.starProjection_eq_self_iff.mpr haQ] at heval
  · rintro ⟨x, hxP, hxa⟩
    have hproj_eq : (fun n => (P n).val.starProjection (x n)) = x := funext fun n =>
      Submodule.starProjection_eq_self_iff.mpr (hxP n)
    have htend : Tendsto (fun n => (P n).val.starProjection (x n)) atTop
        (𝓝 (Q.val.starProjection a)) := by
      have hcont : Continuous (fun p : (W →L[ℂ] W) × W => p.1 p.2) := isBoundedBilinearMap_apply.continuous
      exact (hcont.tendsto (Q.val.starProjection, a)).comp (hP.prodMk_nhds hxa)
    rw [hproj_eq] at htend
    have heq : Q.val.starProjection a = a := tendsto_nhds_unique htend hxa
    exact Submodule.starProjection_eq_self_iff.mp heq

end OMA.P_arxiv_2212_11995

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11995.main := OMA.P_arxiv_2212_11995.solution
