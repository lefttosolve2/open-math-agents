import OMAStatements.S_arxiv_2503_19734

open MeasureTheory Metric Set OMA.S_arxiv_2503_19734
open scoped ENNReal Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_19734.main := by
  intro k hk f hf
  let E := Space k
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hd : Module.finrank ℝ E = k := by simp [E,Space]
  let μ : Measure E := volume
  refine ⟨fun A hA => ?_,?_⟩
  · simpa [surface,μ,hd] using μ.toSphere_apply' hA
  let e := homeomorphUnitSphereProd E
  let g (x : sphere (0:E) 1 × Ioi (0:ℝ)) := f (x.2.val • (x.1 : E))
  have hg : Measurable g := hf.comp (by fun_prop)
  calc
    ∫⁻ x, f x = ∫⁻ x : ({(0:E)}ᶜ : Set E), f x.val ∂(μ.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫⁻ x, g x ∂(μ.toSphere.prod (Measure.volumeIoiPow (k-1))) := by
      have h := μ.measurePreserving_homeomorphUnitSphereProd
      rw [hd] at h
      rw [← h.lintegral_comp_emb e.measurableEmbedding g]
      apply lintegral_congr
      intro x
      change f x.val = f (e.symm (e x)).val
      rw [e.symm_apply_apply]
    _ = ∫⁻ r : Ioi (0:ℝ), (∫⁻ u, f (r.val • (u : E)) ∂μ.toSphere) ∂Measure.volumeIoiPow (k-1) :=
      lintegral_prod_symm' _ hg
    _ = _ := by
      unfold Measure.volumeIoiPow
      have hinner : Measurable (fun r : Ioi (0:ℝ) => ∫⁻ u, f (r.val • (u : E)) ∂μ.toSphere) :=
        (hg.comp measurable_swap).lintegral_prod_right'
      rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hinner]
      exact lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ =>
        ENNReal.ofReal (r^(k-1))*(∫⁻ u, f (r • (u:E)) ∂μ.toSphere))
