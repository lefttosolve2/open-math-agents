import OMAStatements.S_mo_283791

open MeasureTheory Set OMA.S_mo_283791

private lemma triangleCuts_eq :
    triangleCuts =
      ({p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < 1 / 2 ∧ 1 / 2 < p.2 ∧ p.2 < p.1 + 1 / 2} ∪
       {p : ℝ × ℝ | 1 / 2 < p.1 ∧ p.1 ≤ 1 ∧ p.1 - 1 / 2 < p.2 ∧ p.2 < 1 / 2}) := by
  ext ⟨x, y⟩
  simp only [triangleCuts, mem_union, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, h1, h2, h3⟩
    by_cases hxy : x ≤ y
    · rw [min_eq_left hxy, max_eq_right hxy] at h1 h2 h3
      left
      refine ⟨hx0, by linarith, by linarith, by linarith⟩
    · push Not at hxy
      rw [min_eq_right hxy.le, max_eq_left hxy.le] at h1 h2 h3
      right
      refine ⟨by linarith, hx1, by linarith, by linarith⟩
  · rintro (⟨hx0, hx2, hy2, hyx⟩ | ⟨hx2, hx1, hxy, hy2⟩)
    · have hxy : x ≤ y := by linarith
      rw [min_eq_left hxy, max_eq_right hxy]
      refine ⟨⟨hx0, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
    · have hyx : y ≤ x := by linarith
      rw [min_eq_right hyx, max_eq_left hyx]
      refine ⟨⟨by linarith, hx1⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

theorem OMA.solution : type_of% @OMA.S_mo_283791.main := by
  let A : Set (ℝ × ℝ) :=
    {p | 0 ≤ p.1 ∧ p.1 < 1 / 2 ∧ 1 / 2 < p.2 ∧ p.2 < p.1 + 1 / 2}
  let B : Set (ℝ × ℝ) :=
    {p | 1 / 2 < p.1 ∧ p.1 ≤ 1 ∧ p.1 - 1 / 2 < p.2 ∧ p.2 < 1 / 2}
  have hA_meas : MeasurableSet A := by
    have h1 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) ≤ p.1} :=
      measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | p.1 < (1 / 2 : ℝ)} :=
      measurableSet_lt measurable_fst measurable_const
    have h3 : MeasurableSet {p : ℝ × ℝ | (1 / 2 : ℝ) < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h4 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1 + (1 / 2 : ℝ)} :=
      measurableSet_lt measurable_snd (measurable_fst.add measurable_const)
    convert ((h1.inter h2).inter h3).inter h4 using 1
    ext p
    simp [A, and_assoc]
  have hB_meas : MeasurableSet B := by
    have h1 : MeasurableSet {p : ℝ × ℝ | (1 / 2 : ℝ) < p.1} :=
      measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ (1 : ℝ)} :=
      measurableSet_le measurable_fst measurable_const
    have h3 : MeasurableSet {p : ℝ × ℝ | p.1 - (1 / 2 : ℝ) < p.2} :=
      measurableSet_lt (measurable_fst.sub measurable_const) measurable_snd
    have h4 : MeasurableSet {p : ℝ × ℝ | p.2 < (1 / 2 : ℝ)} :=
      measurableSet_lt measurable_snd measurable_const
    convert ((h1.inter h2).inter h3).inter h4 using 1
    ext p
    simp [B, and_assoc]
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro p hA hB
    linarith [hA.2.1, hB.1]
  have hvolA : volume A = ENNReal.ofReal (1 / 8) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hA_meas]
    have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' A) =
        (Ico (0 : ℝ) (1 / 2)).indicator (fun t => ENNReal.ofReal t) x := by
      intro x
      by_cases hx : x ∈ Ico (0 : ℝ) (1 / 2)
      · rw [indicator_of_mem hx]
        have heq : Prod.mk x ⁻¹' A = Ioo (1 / 2 : ℝ) (x + 1 / 2) := by
          ext y
          simp only [A, mem_preimage, mem_ofPred_eq, mem_Ioo]
          exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨hx.1, hx.2, h.1, h.2⟩⟩
        rw [heq, Real.volume_Ioo]
        congr 1
        ring
      · rw [indicator_of_notMem hx]
        have heq : Prod.mk x ⁻¹' A = ∅ := by
          ext y
          simp only [A, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro h
          exact hx ⟨h.1, h.2.1⟩
        rw [heq, measure_empty]
    simp_rw [hslice]
    have hcontA : Continuous (fun t : ℝ => t) := continuous_id
    have hintA : IntegrableOn (fun t : ℝ => t) (Ico (0 : ℝ) (1 / 2)) volume :=
      (hcontA.integrableOn_Icc (a := (0 : ℝ)) (b := 1 / 2)).mono_set Ico_subset_Icc_self
    rw [lintegral_indicator measurableSet_Ico,
      ← ofReal_integral_eq_lintegral_ofReal hintA
        (ae_restrict_of_forall_mem measurableSet_Ico fun x hx => hx.1)]
    congr 1
    rw [MeasureTheory.integral_Ico_eq_integral_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      integral_id]
    norm_num
  have hvolB : volume B = ENNReal.ofReal (1 / 8) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hB_meas]
    have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' B) =
        (Ioc (1 / 2 : ℝ) 1).indicator (fun t => ENNReal.ofReal (1 - t)) x := by
      intro x
      by_cases hx : x ∈ Ioc (1 / 2 : ℝ) 1
      · rw [indicator_of_mem hx]
        have heq : Prod.mk x ⁻¹' B = Ioo (x - 1 / 2) (1 / 2 : ℝ) := by
          ext y
          simp only [B, mem_preimage, mem_ofPred_eq, mem_Ioo]
          exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨hx.1, hx.2, h.1, h.2⟩⟩
        rw [heq, Real.volume_Ioo]
        congr 1
        ring
      · rw [indicator_of_notMem hx]
        have heq : Prod.mk x ⁻¹' B = ∅ := by
          ext y
          simp only [B, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro h
          exact hx ⟨h.1, h.2.1⟩
        rw [heq, measure_empty]
    simp_rw [hslice]
    have hcontB : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
    rw [lintegral_indicator measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal
        (hcontB.integrableOn_Ioc)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
          show (0 : ℝ) ≤ 1 - x
          linarith [hx.2])]
    congr 1
    have hid : IntervalIntegrable (fun x : ℝ => x) volume (1 / 2 : ℝ) 1 :=
      (continuous_id : Continuous fun x : ℝ => x).intervalIntegrable _ _
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    norm_num
  rw [triangleCuts_eq, measure_union hdisj hB_meas, hvolA, hvolB,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  have h14 : (1 / 8 : ℝ) + 1 / 8 = 1 / 4 := by norm_num
  rw [h14, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  simp
