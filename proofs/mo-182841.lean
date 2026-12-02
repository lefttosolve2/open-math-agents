import OMAStatements.S_mo_182841

open Filter MeasureTheory Set Metric Topology
open scoped ENNReal

namespace OMA.Capacity182841

open OMA.S_mo_182841

private def segment : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) 1

private theorem compact_segment : IsCompact segment :=
  isCompact_Icc.image Complex.continuous_ofReal

private theorem segment_nonempty : segment.Nonempty :=
  ⟨0, ⟨0, by simp, by simp⟩⟩

private theorem segment_im {z : ℂ} (hz : z ∈ segment) : z.im = 0 := by
  obtain ⟨x, _, rfl⟩ := hz
  simp

private theorem segment_norm {z : ℂ} (hz : z ∈ segment) : ‖z‖ ≤ 1 := by
  obtain ⟨x, hx, rfl⟩ := hz
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2

private theorem segment_empty_interior : interior segment = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  let w := z + (↑(r / 2) : ℂ) * Complex.I
  have hw : w ∈ ball z r := by
    rw [mem_ball, dist_eq_norm]
    dsimp [w]
    rw [add_sub_cancel_left, Complex.norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 2)]
    linarith
  have hIm := segment_im (hb hw)
  have hzIm := segment_im (interior_subset hz)
  simp only [w, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, hzIm, zero_add] at hIm
  linarith

private theorem empty_of_lipschitz_subset {E : Set ℂ} (hE : E ⊆ segment)
    (hLip : lipschitzBoundary E) : E = ∅ := by
  have hInt : interior E = ∅ :=
    Set.eq_empty_of_subset_empty (segment_empty_interior ▸ interior_mono hE)
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' : x ∈ frontier E := by
    rw [frontier, hInt, Set.sdiff_empty]
    exact subset_closure hx
  obtain ⟨r, u, g, L, hr, hg, hg0, hSide, _⟩ := hLip x hx'
  let v : ℂ := (↑(r / 2) : ℂ) * Complex.I
  let w := x + u.symm v
  have hv : u (w - x) = v := by
    rw [show w - x = u.symm v by dsimp [w]; abel, u.apply_symm_apply]
  have hwBall : w ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, show w - x = u.symm v by dsimp [w]; abel,
      u.symm.norm_map]
    simp only [v, Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 2)]
    linarith
  have hwSide : g (u (w - x)).re < (u (w - x)).im := by
    rw [hv]
    simpa [v, Complex.mul_re, Complex.mul_im, hg0] using (by positivity : 0 < r / 2)
  have hu : Continuous (fun y : ℂ => u (y - x)) :=
    u.continuous.comp (continuous_id.sub continuous_const)
  have hOpen : IsOpen (ball x r ∩ {y | g (u (y - x)).re < (u (y - x)).im}) :=
    isOpen_ball.inter (isOpen_lt (hg.continuous.comp (Complex.continuous_re.comp hu))
      (Complex.continuous_im.comp hu))
  have hwInt : w ∈ interior E :=
    interior_maximal (fun _ hy => hSide _ hy.1 hy.2) hOpen ⟨hwBall, hwSide⟩
  simpa [hInt] using hwInt

private noncomputable def bump (z : ℂ) : ℝ := max 0 (1 - infDist z segment)

private theorem continuous_bump : Continuous bump :=
  continuous_const.max (continuous_const.sub (continuous_infDist_pt _))

private theorem compactSupport_bump : HasCompactSupport bump := by
  change IsCompact (closure (Function.support bump))
  apply (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall, dist_zero_right]
  by_contra! hNorm
  have hDist : ‖z‖ - 1 ≤ infDist z segment := by
    apply (le_infDist segment_nonempty).2
    intro w hw
    have h := norm_le_norm_sub_add z w
    rw [dist_eq_norm]
    linarith [segment_norm hw]
  apply hz
  exact max_eq_left (by linarith)

private theorem superlevel_bump : {z | 1 ≤ bump z} = segment := by
  ext z
  rw [compact_segment.isClosed.mem_iff_infDist_zero segment_nonempty]
  change 1 ≤ max 0 (1 - infDist z segment) ↔ infDist z segment = 0
  constructor
  · intro h
    have h' : 1 ≤ 1 - infDist z segment := (le_max_iff.mp h).resolve_left (by norm_num)
    linarith [infDist_nonneg (x := z) (s := segment)]
  · intro h
    simp [h]

private noncomputable def unitLength : Measure ℝ :=
  volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure unitLength where
  measure_univ := by simp [unitLength, Measure.restrict_apply, Real.volume_Icc]

private noncomputable def segmentMeasure : Measure ℂ :=
  Measure.map Complex.ofReal unitLength

private theorem probability_segment : IsProbabilityMeasure segmentMeasure :=
  Measure.isProbabilityMeasure_map (μ := unitLength) Complex.continuous_ofReal.aemeasurable

private theorem segment_measure_compl : segmentMeasure segmentᶜ = 0 := by
  rw [segmentMeasure, Measure.map_apply Complex.continuous_ofReal.measurable
    compact_segment.isClosed.measurableSet.compl, unitLength, Measure.restrict_apply
    (Complex.continuous_ofReal.measurable compact_segment.isClosed.measurableSet.compl)]
  suffices Complex.ofReal ⁻¹' segmentᶜ ∩ Icc (0 : ℝ) 1 = ∅ by rw [this, measure_empty]
  apply Set.eq_empty_iff_forall_notMem.mpr
  exact fun x hx => hx.1 ⟨x, hx.2, rfl⟩

private theorem measurable_positiveKernel : Measurable positiveKernel := by
  unfold positiveKernel
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const (Real.measurable_log.neg.ennreal_ofReal)

private noncomputable def logBound : ℝ≥0∞ :=
  ∫⁻ t in Icc (-1 : ℝ) 1, positiveKernel |t|

private theorem logBound_lt_top : logBound < ∞ := by
  unfold logBound
  have hLog : Integrable (fun t : ℝ => -Real.log t)
      (volume.restrict (Icc (-1) 1)) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).1
      intervalIntegral.intervalIntegrable_log').neg
  have hEq : (fun t : ℝ => positiveKernel |t|) =ᵐ[volume.restrict (Icc (-1) 1)]
      (fun t => ENNReal.ofReal (-Real.log t)) := by
    filter_upwards [(volume.restrict (Icc (-1 : ℝ) 1)).ae_ne 0] with t ht
    simp [positiveKernel, ht, Real.log_abs]
  rw [lintegral_congr_ae hEq]
  exact hLog.lintegral_lt_top

private theorem map_shift_le (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    Measure.map (fun y : ℝ => y - x) unitLength ≤ volume.restrict (Icc (-1) 1) := by
  have hm : Measurable (fun y : ℝ => y - x) := measurable_id.sub_const x
  have hmap := measurePreserving_sub_right (volume : Measure ℝ) x
  refine Measure.le_iff.mpr fun A hA => ?_
  have hEq : volume ((fun y : ℝ => y - x) ⁻¹' (A ∩ Icc (-1) 1)) =
      volume (A ∩ Icc (-1) 1) := by
    rw [← Measure.map_apply hm (hA.inter measurableSet_Icc), hmap.map_eq]
  rw [Measure.map_apply hm hA, unitLength, Measure.restrict_apply (hm hA),
    Measure.restrict_apply hA, ← hEq]
  apply measure_mono
  intro y hy
  exact ⟨hy.1, by
    have hy' : y ∈ Icc (0 : ℝ) 1 := hy.2
    constructor <;> linarith [hx.1, hx.2, hy'.1, hy'.2]⟩

private theorem slice_bound (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫⁻ y, positiveKernel (dist (x : ℂ) (y : ℂ)) ∂unitLength) ≤ logBound := by
  have hm : Measurable (fun y : ℝ => y - x) := measurable_id.sub_const x
  rw [show (fun y : ℝ => positiveKernel (dist (x : ℂ) (y : ℂ))) =
      (fun y => positiveKernel |y - x|) by
    funext y
    rw [dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]]
  calc
    _ = ∫⁻ y : ℝ, positiveKernel |y| ∂Measure.map (fun y : ℝ => y - x) unitLength :=
      (lintegral_map (measurable_positiveKernel.comp continuous_abs.measurable) hm).symm
    _ ≤ logBound := lintegral_mono' (map_shift_le x hx) le_rfl

private theorem positive_energy_lt_top :
    (∫⁻ z : ℂ × ℂ, positiveKernel (dist z.1 z.2) ∂segmentMeasure.prod segmentMeasure) < ∞ := by
  have hm := Complex.continuous_ofReal.measurable
  have hk : Measurable (fun z : ℂ × ℂ => positiveKernel (dist z.1 z.2)) :=
    measurable_positiveKernel.comp (measurable_fst.dist measurable_snd)
  rw [segmentMeasure, Measure.map_prod_map _ _ hm hm, lintegral_map hk (hm.prodMap hm)]
  change (∫⁻ z, (((fun z : ℂ × ℂ => positiveKernel (dist z.1 z.2))) ∘ Prod.map Complex.ofReal Complex.ofReal) z
    ∂unitLength.prod unitLength) < ∞
  rw [lintegral_prod _ (hk.comp (hm.prodMap hm)).aemeasurable]
  calc
    _ ≤ ∫⁻ _ : ℝ, logBound ∂unitLength := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Icc (a := (0 : ℝ)) (b := 1))] with x hx
      exact slice_bound x hx
    _ < ∞ := by simpa using logBound_lt_top

private theorem negative_energy_zero :
    (∫⁻ z : ℂ × ℂ, ENNReal.ofReal (Real.log (dist z.1 z.2))
      ∂segmentMeasure.prod segmentMeasure) = 0 := by
  have hm := Complex.continuous_ofReal.measurable
  have hk : Measurable (fun z : ℂ × ℂ => ENNReal.ofReal (Real.log (dist z.1 z.2))) :=
    (Real.measurable_log.comp (measurable_fst.dist measurable_snd)).ennreal_ofReal
  rw [segmentMeasure, Measure.map_prod_map _ _ hm hm, lintegral_map hk (hm.prodMap hm)]
  change (∫⁻ z, (((fun z : ℂ × ℂ => ENNReal.ofReal (Real.log (dist z.1 z.2)))) ∘ Prod.map Complex.ofReal Complex.ofReal) z
    ∂unitLength.prod unitLength) = 0
  rw [lintegral_prod _ (hk.comp (hm.prodMap hm)).aemeasurable]
  have hAE : ∀ᵐ x ∂unitLength, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hZero : (fun x : ℝ => ∫⁻ y : ℝ, ENNReal.ofReal (Real.log (dist (x : ℂ) (y : ℂ)))
      ∂unitLength) =ᵐ[unitLength] 0 := by
    filter_upwards [hAE] with x hx
    change (∫⁻ y : ℝ, ENNReal.ofReal (Real.log (dist (x : ℂ) (y : ℂ))) ∂unitLength) = 0
    apply (lintegral_eq_zero_iff (show Measurable (fun y : ℝ =>
      ENNReal.ofReal (Real.log (dist (x : ℂ) (y : ℂ)))) from
      (hk.comp (hm.prodMap hm)).comp (measurable_const.prodMk measurable_id))).2
    filter_upwards [hAE] with y hy
    have hd : dist (x : ℂ) (y : ℂ) ≤ 1 := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    exact ENNReal.ofReal_eq_zero.mpr (Real.log_nonpos dist_nonneg hd)
  simpa using lintegral_congr_ae hZero

private theorem positive_capacity_segment : 0 < capacity segment := by
  have hFinite : energy segmentMeasure ≠ ⊤ := by
    simp only [energy, negative_energy_zero, EReal.coe_ennreal_zero, sub_zero,
      ne_eq, EReal.coe_ennreal_eq_top_iff]
    exact positive_energy_lt_top.ne
  have hPos : 0 < EReal.exp (-energy segmentMeasure) := by
    rw [pos_iff_ne_zero, ne_eq, EReal.exp_eq_zero_iff, EReal.neg_eq_bot_iff]
    exact hFinite
  unfold capacity
  exact hPos.trans_le (le_iSup_of_le ⟨segment, compact_segment, Set.Subset.rfl⟩
    (le_iSup_of_le ⟨segmentMeasure, probability_segment, segment_measure_compl⟩ le_rfl))

private theorem capacity_empty : capacity ∅ = 0 := by
  apply le_antisymm _ zero_le
  unfold capacity
  refine iSup_le fun K => iSup_le fun ⟨μ, hProb, hSupport⟩ => ?_
  have hK : K.val = ∅ := Set.eq_empty_of_subset_empty K.property.2
  rw [hK, Set.compl_empty, hProb.measure_univ] at hSupport
  exact (one_ne_zero hSupport).elim

end OMA.Capacity182841

open OMA.S_mo_182841 OMA.Capacity182841

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182841.main) := by
  intro h
  obtain ⟨S, hS, hLim⟩ := h bump continuous_bump compactSupport_bump
    (fun _ => le_max_left _ _) 1 zero_lt_one
  change Tendsto (fun n => capacity (S n)) atTop (𝓝 (capacity {z | 1 ≤ bump z})) at hLim
  rw [superlevel_bump] at hLim
  have hEmpty (n : ℕ) : S n = ∅ :=
    empty_of_lipschitz_subset (superlevel_bump ▸ (hS n).1) (hS n).2
  simp only [hEmpty, capacity_empty] at hLim
  have hZero : capacity segment = 0 :=
    tendsto_nhds_unique hLim tendsto_const_nhds
  exact positive_capacity_segment.ne' hZero
