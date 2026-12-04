import OMAStatements.S_arxiv_2212_11995

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11995.main := by
  intro W _ _ _ d hd P Q hP a
  have evalContinuous : Continuous (fun p : (W →L[ℂ] W) × W => p.1 p.2) :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ)).continuous
  have projectionLimit {x : ℕ → W} {b : W} (hx : Tendsto x atTop (𝓝 b)) :
      Tendsto (fun n => (P n).val.starProjection (x n)) atTop
        (𝓝 (Q.val.starProjection b)) :=
    (evalContinuous.tendsto (Q.val.starProjection, b)).comp (hP.prodMk_nhds hx)
  constructor
  · intro ha
    refine ⟨fun n => (P n).val.starProjection a, fun n => (P n).val.starProjection_apply_mem a, ?_⟩
    have hfixed : Q.val.starProjection a = a := Submodule.starProjection_eq_self_iff.mpr ha
    simpa only [hfixed] using (projectionLimit (x := fun _ => a) (b := a) tendsto_const_nhds)
  · rintro ⟨x, hx, hxlim⟩
    have hlim : Tendsto x atTop (𝓝 (Q.val.starProjection a)) :=
      (projectionLimit hxlim).congr fun n => Submodule.starProjection_eq_self_iff.mpr (hx n)
    exact Submodule.starProjection_eq_self_iff.mp (tendsto_nhds_unique hlim hxlim)
