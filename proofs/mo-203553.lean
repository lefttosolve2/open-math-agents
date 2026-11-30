import OMAStatements.S_mo_203553

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_203553.main := by
  classical
  intro X Y m₀ mX mY μ ν _ _ hm K hK hprob hcond f hf
  let F := if StronglyMeasurable f then f else hf.1.mk f
  have hF : StronglyMeasurable F := by
    by_cases h : StronglyMeasurable f
    · simp [F, h]
    · simpa [F, h] using hf.1.stronglyMeasurable_mk
  have hFeq : F =ᵐ[μ.prod ν] f := by
    by_cases h : StronglyMeasurable f
    · simp [F, h]
    · simpa [F, h] using hf.1.ae_eq_mk.symm
  have hFi : Integrable F (μ.prod ν) := hf.congr hFeq.symm
  let κ : @Kernel (X × Y) X (m₀.prod mY) mX :=
    @Kernel.mk (X × Y) X (m₀.prod mY) mX (fun p => K p.1)
      (hK.comp (@measurable_fst X Y m₀ mY))
  have _ : IsMarkovKernel κ := ⟨fun p => hprob p.1⟩
  let g (p : X × Y) := ∫ z, F (z, p.2) ∂K p.1
  have hg : StronglyMeasurable[m₀.prod mY] g := by
    have hproj : @Measurable ((X × Y) × X) (X × Y) ((m₀.prod mY).prod mX) (mX.prod mY)
        (fun p => (p.2, p.1.2)) := measurable_snd.prodMk measurable_fst.snd
    change StronglyMeasurable[m₀.prod mY]
      (fun p : X × Y => ∫ z, (F ∘ fun q => (q.2, q.1.2)) (p, z) ∂κ p)
    exact (hF.comp_measurable hproj).integral_kernel_prod_right' (κ := κ)
  have hmp : m₀.prod mY ≤ mX.prod mY :=
    sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl
  have hg' : StronglyMeasurable g := hg.mono hmp
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · intro h p
    simp [g, F, h]
  · have hnull (s : Set X) (hs : MeasurableSet s) (hn : μ s = 0) :
        ∀ᵐ x ∂μ, K x s = 0 := by
      let u := s.indicator (fun _ : X => (1 : ℝ))
      have hui : Integrable u μ := (integrable_const _).indicator hs
      have huz : u =ᵐ[μ] (0 : X → ℝ) := by
        filter_upwards [show ∀ᵐ z ∂μ, z ∉ s from ae_iff.mpr (by simpa using hn)] with z hz
        simp [u, hz]
      have hu := (hcond u hui).trans (condExp_congr_ae (m := m₀) huz)
      filter_upwards [hu] with x hx
      have _ := hprob x
      have hz : (K x s).toReal = 0 := by
        have he : (∫ z, s.indicator (fun _ : X => (1 : ℝ)) z ∂K x) = 0 := by
          simpa only [condExp_zero, Pi.zero_apply] using hx
        exact (integral_indicator_one (μ := K x) hs).symm.trans he
      exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
    have hs : ∀ᵐ y ∂ν, ∀ᵐ z ∂μ, F (z, y) = f (z, y) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hFeq)
    filter_upwards [hs] with y hy
    let bad : Set X := {z | F (z, y) ≠ f (z, y)}
    have hn : μ bad = 0 := ae_iff.mp hy
    have hnull' := hnull (toMeasurable μ bad) (measurableSet_toMeasurable _ _)
      ((measure_toMeasurable _).trans hn)
    filter_upwards [hnull'] with x hx
    apply integral_congr_ae
    apply ae_iff.mpr
    exact measure_mono_null (subset_toMeasurable μ bad) hx
  · have hsec : ∀ᵐ y ∂ν, Integrable (fun x => F (x, y)) μ ∧
        (fun x => g (x, y)) =ᵐ[μ] μ[(fun x => F (x, y)) | m₀] := by
      filter_upwards [hFi.prod_left_ae] with y hy
      exact ⟨hy, hcond _ hy⟩
    have hgi : Integrable g (μ.prod ν) := by
      apply (integrable_prod_iff' hg'.aestronglyMeasurable).mpr
      constructor
      · filter_upwards [hsec] with y hy
        exact integrable_condExp.congr hy.2.symm
      · apply hFi.integral_norm_prod_right.mono'
          (hg'.norm.integral_prod_left'.aestronglyMeasurable)
        filter_upwards [hsec] with y hy
        rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
          integral_congr_ae (hy.2.mono (fun _ hx => congrArg norm hx))]
        exact integral_norm_condExp_le _
    apply (Filter.EventuallyEq.trans ?_ (condExp_congr_ae hFeq))
    refine ae_eq_condExp_of_forall_setIntegral_eq hmp hFi (fun _ _ _ => hgi.integrableOn) ?_
      hg.aestronglyMeasurable
    intro s hs _
    have hs' := hmp s hs
    rw [← integral_indicator hs', ← integral_indicator hs',
      integral_prod_symm _ (hgi.indicator hs'), integral_prod_symm _ (hFi.indicator hs')]
    apply integral_congr_ae
    filter_upwards [hsec] with y hy
    let t : Set X := (fun x => (x, y)) ⁻¹' s
    have ht : MeasurableSet[m₀] t := (@measurable_prodMk_right X Y m₀ mY y) hs
    have ht' := hm t ht
    have hc (v : X × Y → ℝ) : (fun x => s.indicator v (x, y)) =
        t.indicator (fun x => v (x, y)) := by
      funext x
      by_cases hx : (x, y) ∈ s <;>
        simp [Set.indicator, t, hx]
    rw [hc g, hc F, integral_indicator ht', integral_indicator ht']
    exact (setIntegral_congr_ae ht' (hy.2.mono fun _ h _ => h)).trans
      (setIntegral_condExp hm hy.1 ht)
