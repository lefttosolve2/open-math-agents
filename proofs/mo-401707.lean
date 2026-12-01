import OMAStatements.S_mo_401707
open Set Metric MeasureTheory MeasureTheory.Measure Filter
open scoped Topology
private abbrev E := EuclideanSpace ℝ (Fin 2)
private theorem circlemass : 0 < (μH[1] : Measure E).real (sphere 0 1) := by
  let e := Complex.orthonormalBasisOneI.repr
  have he : (μH[1] : Measure E) (sphere 0 1) = (μH[1] : Measure ℂ) (sphere 0 1) := by
    simpa [e.image_sphere] using e.toIsometryEquiv.hausdorffMeasure_image 1 (sphere 0 1)
  unfold Measure.real
  rw [he]
  apply ENNReal.toReal_pos
  · intro hz
    have hc := (isPreconnected_sphere (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num) 0 1).image Complex.re Complex.continuous_re.continuousOn
    have ha : (0 : ℝ) ∈ Complex.re '' sphere 0 1 := ⟨Complex.I, by simp, by simp⟩
    have hb : (1 : ℝ) ∈ Complex.re '' sphere 0 1 := ⟨1, by simp, by simp⟩
    have h := measure_mono (μ := μH[1]) (hc.Icc_subset ha hb)
    have h' := Complex.reCLM.lipschitz.lipschitzOnWith (s := sphere 0 1) |>.hausdorffMeasure_image_le (d := 1) (by norm_num)
    change μH[1] (Complex.re '' sphere 0 1) ≤ _ at h'
    rw [hz, mul_zero] at h'
    have h'' := h.trans h'
    rw [← segment_eq_Icc (by norm_num : (0:ℝ) ≤ 1), hausdorffMeasure_segment] at h''
    simp at h''
  · have h := (lipschitzWith_circleMap 0 1).lipschitzOnWith (s := Ioc 0 (2*Real.pi)) |>.hausdorffMeasure_image_le (d := 1) (by norm_num)
    rw [image_circleMap_Ioc, abs_one] at h
    apply ne_top_of_le_ne_top _ h
    apply ENNReal.mul_ne_top
    · simp
    · apply ne_top_of_le_ne_top _ (measure_mono Ioc_subset_Icc_self)
      rw [← segment_eq_Icc (by positivity : (0:ℝ) ≤ 2*Real.pi), hausdorffMeasure_segment]
      exact edist_ne_top _ _

theorem OMA.solution : type_of% @OMA.S_mo_401707.main := by
  classical
  intro H
  let φ : E → ℝ := fun x => ‖x‖ - 1
  let W : Set E := closedBall 0 2 ∩ {x | (1/2 : ℝ) ≤ ‖x‖}
  have hw : IsCompact W := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have lev : φ ⁻¹' {0} = sphere 0 1 := by ext x; simp [φ, sub_eq_zero]
  have hn : (φ ⁻¹' {0}).Nonempty := by
    rw [lev]; exact ⟨Complex.orthonormalBasisOneI.repr 1, by simp⟩
  have hint : φ ⁻¹' {0} ⊆ interior W := by
    rw [lev]
    apply Subset.trans (b := ball 0 2 ∩ {x : E | 1/2 < ‖x‖}) _ (interior_maximal _ (isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)))
    · intro x hx; simp at hx; simp [mem_ball,hx]; norm_num
    · exact fun x hx => ⟨ball_subset_closedBall hx.1, (show (1/2:ℝ) < ‖x‖ from hx.2).le⟩
  have nx : ∀ x ∈ W, x ≠ 0 := by intro x hx he; have := hx.2; subst x; norm_num at this
  have hd : ContDiffOn ℝ 1 φ W := fun x hx => ((contDiffAt_norm ℝ (nx x hx)).sub contDiffAt_const).contDiffWithinAt
  have hf : ∀ x ∈ W, fderiv ℝ φ x ≠ 0 := by
    intro x hx
    dsimp [φ]; rw [fderiv_sub_const]
    intro hz
    have hm := norm_fderiv_norm ((contDiffAt_norm ℝ (n := 1) (nx x hx)).differentiableAt (by simp))
    rw [hz] at hm; norm_num at hm
  have hsmall : ∀ t : ℝ, |t| < 1/2 → φ ⁻¹' {t} ⊆ W := by
    intro t ht x hx; change ‖x‖ - 1 = t at hx
    rw [abs_lt] at ht
    constructor
    · simp only [mem_closedBall, dist_zero_right]; linarith
    · change 1/2 ≤ ‖x‖; linarith
  let S : Set E := sphere 0 1
  let f : E → ℝ := S.indicator 1
  have hs : MeasurableSet S := isClosed_sphere.measurableSet
  have hi : Integrable f := (integrableOn_const (C := (1:ℝ)) (isCompact_sphere (0:E) 1).measure_ne_top).integrable_indicator hs
  have ht := H φ W hn hw hint hd hf ⟨1/2, by norm_num, hsmall⟩ f hi
  have hmeas (t : ℝ) : MeasurableSet (φ ⁻¹' {t}) := (continuous_norm.sub continuous_const).measurable (measurableSet_singleton t)
  have hzero (t : ℝ) (ht : t ≠ 0) : (∫ x in φ ⁻¹' {t}, f x ∂μH[1]) = 0 := by
    calc
      _ = ∫ _x in φ ⁻¹' {t}, (0:ℝ) ∂μH[1] := by
        apply setIntegral_congr_fun (hmeas t); intro x hx
        apply indicator_of_notMem
        intro h; change x ∈ sphere 0 1 at h; simp at h
        change ‖x‖ - 1 = t at hx; apply ht; linarith
      _ = _ := by simp
  have ht' : Tendsto (fun t : ℝ => ∫ x in φ ⁻¹' {t}, f x ∂μH[1]) (𝓝[≠] 0) (𝓝 0) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hzero t ht).symm
  have eq := tendsto_nhds_unique ht ht'
  rw [lev] at eq
  have val : (∫ x in S, f x ∂μH[1]) = (μH[1] : Measure E).real S := by
    change (∫ x in S, S.indicator 1 x ∂μH[1]) = _
    rw [integral_indicator_one hs, Measure.real, Measure.restrict_apply hs, inter_self]; rfl
  exact (ne_of_gt circlemass) (val.symm.trans eq)
