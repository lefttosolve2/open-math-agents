import OMAStatements.S_mo_382918

namespace OMA.P_mo_382918

open MeasureTheory Metric Set
open scoped ENNReal NNReal

lemma log_one_add_le_two_sqrt {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ 2 * Real.sqrt t := by
  have h1 : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by linarith)
  have h2 : Real.log (1 + t) = 2 * Real.log (Real.sqrt (1 + t)) := by
    have hsq : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
    conv_lhs => rw [← hsq, Real.log_pow]
    norm_num
  have h3 : Real.log (Real.sqrt (1 + t)) ≤ Real.sqrt (1 + t) - 1 :=
    Real.log_le_sub_one_of_pos h1
  have h4 : Real.sqrt (1 + t) ≤ 1 + Real.sqrt t := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t]
  linarith

lemma log_div_le {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : |a - b| ≤ h) :
    |Real.log (a / b)| ≤ Real.log (1 + h / a) + Real.log (1 + h / b) := by
  have hh : 0 ≤ h := le_trans (abs_nonneg _) hab
  have hna : 0 ≤ Real.log (1 + h / a) := Real.log_nonneg (by linarith [div_nonneg hh ha.le])
  have hnb : 0 ≤ Real.log (1 + h / b) := Real.log_nonneg (by linarith [div_nonneg hh hb.le])
  rcases le_total b a with hba | hab'
  · have h1 : 1 ≤ a / b := (one_le_div hb).mpr hba
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    have h2 : a / b ≤ 1 + h / b := by
      have : a - b ≤ h := le_trans (le_abs_self _) hab
      rw [one_add_div hb.ne']
      exact div_le_div_of_nonneg_right (by linarith) hb.le
    have h3 : Real.log (a / b) ≤ Real.log (1 + h / b) :=
      Real.log_le_log (div_pos ha hb) h2
    linarith
  · have h1 : 1 ≤ b / a := (one_le_div ha).mpr hab'
    have hneg : Real.log (a / b) = -Real.log (b / a) := by
      rw [← Real.log_inv, inv_div]
    rw [hneg, abs_neg, abs_of_nonneg (Real.log_nonneg h1)]
    have h2 : b / a ≤ 1 + h / a := by
      have : b - a ≤ h := by
        have := neg_le_abs (a - b)
        linarith
      rw [one_add_div ha.ne']
      exact div_le_div_of_nonneg_right (by linarith) ha.le
    have h3 : Real.log (b / a) ≤ Real.log (1 + h / a) :=
      Real.log_le_log (div_pos hb ha) h2
    linarith

lemma norm_sub_le_norm_one_sub_mul_conj {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖z - w‖ ≤ ‖1 - z * star w‖ := by
  have hsq : ‖z - w‖ ^ 2 ≤ ‖1 - z * star w‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hz' : z.re * z.re + z.im * z.im < 1 := by
      have := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg z]
    have hw' : w.re * w.re + w.im * w.im < 1 := by
      have := Complex.normSq_eq_norm_sq w
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg w]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    nlinarith
  nlinarith [norm_nonneg (z - w), norm_nonneg (1 - z * star w)]

lemma kernel_diff_bound {z₁ z₂ w : ℂ}
    (hz₁ : z₁ ∈ OMA.S_mo_382918.unitDisk) (hz₂ : z₂ ∈ OMA.S_mo_382918.unitDisk)
    (hw : w ∈ OMA.S_mo_382918.unitDisk) (hw₁ : w ≠ z₁) (hw₂ : w ≠ z₂) :
    |Real.log (‖z₁ - w‖ / ‖1 - z₁ * star w‖) - Real.log (‖z₂ - w‖ / ‖1 - z₂ * star w‖)| ≤
      2 * Real.log (1 + ‖z₁ - z₂‖ / ‖z₁ - w‖) + 2 * Real.log (1 + ‖z₁ - z₂‖ / ‖z₂ - w‖) := by
  rw [OMA.S_mo_382918.unitDisk, Metric.mem_ball, dist_zero_right] at hz₁ hz₂ hw
  have ha₁ : 0 < ‖z₁ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₁.symm)
  have ha₂ : 0 < ‖z₂ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₂.symm)
  have hb₁_ge : ‖z₁ - w‖ ≤ ‖1 - z₁ * star w‖ := norm_sub_le_norm_one_sub_mul_conj hz₁ hw
  have hb₂_ge : ‖z₂ - w‖ ≤ ‖1 - z₂ * star w‖ := norm_sub_le_norm_one_sub_mul_conj hz₂ hw
  have hb₁ : 0 < ‖1 - z₁ * star w‖ := lt_of_lt_of_le ha₁ hb₁_ge
  have hb₂ : 0 < ‖1 - z₂ * star w‖ := lt_of_lt_of_le ha₂ hb₂_ge
  have hrewrite :
      Real.log (‖z₁ - w‖ / ‖1 - z₁ * star w‖) - Real.log (‖z₂ - w‖ / ‖1 - z₂ * star w‖) =
        Real.log (‖z₁ - w‖ / ‖z₂ - w‖) - Real.log (‖1 - z₁ * star w‖ / ‖1 - z₂ * star w‖) := by
    rw [Real.log_div ha₁.ne' hb₁.ne', Real.log_div ha₂.ne' hb₂.ne',
      Real.log_div ha₁.ne' ha₂.ne', Real.log_div hb₁.ne' hb₂.ne']
    ring
  rw [hrewrite]
  have hdiff_a : |‖z₁ - w‖ - ‖z₂ - w‖| ≤ ‖z₁ - z₂‖ := by
    have := abs_norm_sub_norm_le (z₁ - w) (z₂ - w)
    simpa [sub_sub_sub_cancel_right] using this
  have hdiff_b : |‖1 - z₁ * star w‖ - ‖1 - z₂ * star w‖| ≤ ‖z₁ - z₂‖ := by
    have h1 := abs_norm_sub_norm_le (1 - z₁ * star w) (1 - z₂ * star w)
    have h2 : (1 - z₁ * star w) - (1 - z₂ * star w) = -(z₁ - z₂) * star w := by ring
    rw [h2, norm_mul, norm_neg, norm_star] at h1
    have h3 : ‖z₁ - z₂‖ * ‖w‖ ≤ ‖z₁ - z₂‖ * 1 :=
      mul_le_mul_of_nonneg_left hw.le (norm_nonneg _)
    linarith
  have hA := log_div_le ha₁ ha₂ hdiff_a
  have hB := log_div_le hb₁ hb₂ hdiff_b
  have hB1 : Real.log (1 + ‖z₁ - z₂‖ / ‖1 - z₁ * star w‖) ≤
      Real.log (1 + ‖z₁ - z₂‖ / ‖z₁ - w‖) := by
    apply Real.log_le_log (by positivity)
    linarith [div_le_div_of_nonneg_left (norm_nonneg (z₁ - z₂)) ha₁ hb₁_ge]
  have hB2 : Real.log (1 + ‖z₁ - z₂‖ / ‖1 - z₂ * star w‖) ≤
      Real.log (1 + ‖z₁ - z₂‖ / ‖z₂ - w‖) := by
    apply Real.log_le_log (by positivity)
    linarith [div_le_div_of_nonneg_left (norm_nonneg (z₁ - z₂)) ha₂ hb₂_ge]
  have htri := abs_sub (Real.log (‖z₁ - w‖ / ‖z₂ - w‖))
    (Real.log (‖1 - z₁ * star w‖ / ‖1 - z₂ * star w‖))
  linarith

lemma kernel_abs_bound {z w : ℂ}
    (hz : z ∈ OMA.S_mo_382918.unitDisk) (hw : w ∈ OMA.S_mo_382918.unitDisk) (hwz : w ≠ z) :
    |Real.log (‖z - w‖ / ‖1 - z * star w‖)| ≤ Real.log (1 + 2 / ‖z - w‖) := by
  rw [OMA.S_mo_382918.unitDisk, Metric.mem_ball, dist_zero_right] at hz hw
  have ha : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz.symm)
  have hb_ge : ‖z - w‖ ≤ ‖1 - z * star w‖ := norm_sub_le_norm_one_sub_mul_conj hz hw
  have hb : 0 < ‖1 - z * star w‖ := lt_of_lt_of_le ha hb_ge
  have hle1 : ‖z - w‖ / ‖1 - z * star w‖ ≤ 1 := (div_le_one hb).mpr hb_ge
  have hneg : Real.log (‖z - w‖ / ‖1 - z * star w‖) ≤ 0 :=
    Real.log_nonpos (div_nonneg ha.le hb.le) hle1
  rw [abs_of_nonpos hneg, ← Real.log_inv, inv_div]
  have hb_le2 : ‖1 - z * star w‖ ≤ 2 := by
    calc ‖1 - z * star w‖ ≤ ‖(1 : ℂ)‖ + ‖z * star w‖ := norm_sub_le _ _
    _ = 1 + ‖z‖ * ‖w‖ := by simp
    _ ≤ 1 + 1 * 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
    _ = 2 := by norm_num
  apply Real.log_le_log (div_pos hb ha)
  calc ‖1 - z * star w‖ / ‖z - w‖ ≤ 2 / ‖z - w‖ :=
        div_le_div_of_nonneg_right hb_le2 ha.le
    _ ≤ 1 + 2 / ‖z - w‖ := by linarith

lemma integrable_Icc_abs_rpow :
    Integrable (fun x : ℝ => Set.indicator (Set.Icc (-1 : ℝ) 1)
      (fun t => |t| ^ (-(3 : ℝ) / 4)) x) volume := by
  rw [integrable_indicator_iff measurableSet_Icc]
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(3 : ℝ) / 4)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hpos : IntegrableOn (fun t : ℝ => |t| ^ (-(3 : ℝ) / 4)) (Set.Ioc 0 1) volume := by
    refine h1.1.congr_fun (fun t ht => ?_) measurableSet_Ioc
    simp [abs_of_pos ht.1]
  have hneg : IntegrableOn (fun t : ℝ => |t| ^ (-(3 : ℝ) / 4)) (Set.Ico (-1) 0) volume := by
    have hcomp := hpos.comp_neg
    rw [Set.neg_Ioc, neg_zero] at hcomp
    refine hcomp.congr_fun (fun t _ => ?_) measurableSet_Ico
    simp [abs_neg]
  have hdiff : (Set.Ico (-1 : ℝ) 0 ∪ Set.Ioc 0 1 : Set ℝ) = Set.Icc (-1 : ℝ) 1 \ {0} := by
    ext x; simp only [Set.mem_union, Set.mem_Ico, Set.mem_Ioc, Set.mem_sdiff, Set.mem_Icc,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, by linarith⟩, ne_of_lt h2⟩
      · exact ⟨⟨by linarith, h2⟩, ne_of_gt h1⟩
    · rintro ⟨⟨h1, h2⟩, h0⟩
      rcases lt_or_gt_of_ne h0 with hx | hx
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨hx, h2⟩
  have hunion : (Set.Ico (-1 : ℝ) 0 ∪ Set.Ioc 0 1 : Set ℝ) =ᵐ[volume] Set.Icc (-1 : ℝ) 1 := by
    rw [hdiff]
    exact sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton 0))
  exact (hneg.union hpos).congr_set_ae hunion.symm

lemma integrable_one_add_sq_rpow :
    Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-(3 : ℝ) / 4)) volume := by
  have hcont : Continuous (fun x : ℝ => (1 + x ^ 2) ^ (-(3 : ℝ) / 4)) := by
    refine Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
  have hIcc : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ (-(3 : ℝ) / 4)) (Set.Icc (-1) 1) volume :=
    hcont.continuousOn.integrableOn_Icc
  have hIoi_pow : IntegrableOn (fun x : ℝ => x ^ (-(3 : ℝ) / 2)) (Set.Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hIoi : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ (-(3 : ℝ) / 4)) (Set.Ioi 1) volume := by
    refine hIoi_pow.mono' hcont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + x ^ 2) ^ (-(3 : ℝ) / 4) ≤ (x ^ 2) ^ (-(3 : ℝ) / 4) := by
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      _ = x ^ (-(3 : ℝ) / 2) := by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]; norm_num
  have hIio : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ (-(3 : ℝ) / 4)) (Set.Iio (-1)) volume := by
    have hcomp := hIoi.comp_neg
    rw [Set.neg_Ioi] at hcomp
    refine hcomp.congr_fun (fun x _ => ?_) measurableSet_Iio
    simp
  have huniv : (Set.univ : Set ℝ) = Set.Iio (-1) ∪ Set.Icc (-1) 1 ∪ Set.Ioi 1 := by
    ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    by_cases h1 : x < -1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x ≤ 1
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (by linarith)
  rw [← integrableOn_univ, huniv]
  exact (hIio.union hIcc).union hIoi

lemma map_equivRealProd_eq_smul :
    Measure.map (Complex.equivRealProdCLM : ℂ → ℝ × ℝ) (volume : Measure ℂ) =
      (Measure.map (Complex.equivRealProdCLM : ℂ → ℝ × ℝ) (volume : Measure ℂ)).addHaarScalarFactor
        (volume : Measure (ℝ × ℝ)) • (volume : Measure (ℝ × ℝ)) := by
  have : (Measure.map (Complex.equivRealProdCLM : ℂ → ℝ × ℝ) (volume : Measure ℂ)).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map volume Complex.equivRealProdCLM.toLinearEquiv.toAddMonoidHom
      Complex.equivRealProdCLM.continuous Complex.equivRealProdCLM.surjective
      (by
        rw [Filter.Tendsto]
        intro s hs
        rw [Filter.mem_map, Filter.mem_cocompact]
        rw [Filter.mem_cocompact] at hs
        rcases hs with ⟨K, hK, hKs⟩
        refine ⟨Complex.equivRealProdCLM.symm '' K,
          hK.image Complex.equivRealProdCLM.symm.continuous, ?_⟩
        intro x hx
        apply hKs
        intro hmem
        exact hx ⟨Complex.equivRealProdCLM x, hmem, Complex.equivRealProdCLM.symm_apply_apply x⟩)
  exact Measure.isAddLeftInvariant_eq_smul _ _

lemma integrable_log_one_add_inv_norm_cube :
    Integrable (fun u : ℂ => (Real.log (1 + 1 / ‖u‖)) ^ 3) volume := by
  let g1 : ℝ → ℝ := fun x => Set.indicator (Set.Icc (-1 : ℝ) 1) (fun t => |t| ^ (-(3 : ℝ) / 4)) x
  let g2 : ℝ → ℝ := fun x => (1 + x ^ 2) ^ (-(3 : ℝ) / 4)
  have hprod1 : Integrable (fun p : ℝ × ℝ => 8 * (g1 p.1 * g1 p.2)) volume :=
    (integrable_Icc_abs_rpow.mul_prod integrable_Icc_abs_rpow).const_mul 8
  have hprod2 : Integrable (fun p : ℝ × ℝ => 4 * (g2 p.1 * g2 p.2)) volume :=
    (integrable_one_add_sq_rpow.mul_prod integrable_one_add_sq_rpow).const_mul 4
  have hprod : Integrable (fun p : ℝ × ℝ => 8 * (g1 p.1 * g1 p.2) + 4 * (g2 p.1 * g2 p.2)) volume :=
    hprod1.add hprod2
  have hdom : Integrable (fun u : ℂ =>
      8 * (g1 u.re * g1 u.im) + 4 * (g2 u.re * g2 u.im)) volume := by
    have hprod_map : Integrable (fun p : ℝ × ℝ => 8 * (g1 p.1 * g1 p.2) + 4 * (g2 p.1 * g2 p.2))
        (Measure.map (Complex.equivRealProdCLM : ℂ → ℝ × ℝ) (volume : Measure ℂ)) := by
      rw [map_equivRealProd_eq_smul]
      exact hprod.smul_measure ENNReal.coe_ne_top
    exact (integrable_map_measure hprod_map.aestronglyMeasurable
      Complex.equivRealProdCLM.continuous.measurable.aemeasurable).mp hprod_map
  have hmeas : AEStronglyMeasurable (fun u : ℂ => (Real.log (1 + 1 / ‖u‖)) ^ 3) volume := by
    have : Measurable (fun u : ℂ => (Real.log (1 + 1 / ‖u‖)) ^ 3) := by fun_prop
    exact this.aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  have hne : ∀ᵐ u : ℂ ∂volume, u.re ≠ 0 ∧ u.im ≠ 0 := by
    have h0 : (volume : Measure ℂ) {u : ℂ | u.re = 0 ∨ u.im = 0} = 0 := by
      have hsub : {u : ℂ | u.re = 0 ∨ u.im = 0} =
          (Complex.equivRealProdCLM : ℂ → ℝ × ℝ) ⁻¹' ({p : ℝ × ℝ | p.1 = 0} ∪ {p : ℝ × ℝ | p.2 = 0}) := by
        ext u; rfl
      rw [hsub]
      have hms : MeasurableSet ({p : ℝ × ℝ | p.1 = 0} ∪ {p : ℝ × ℝ | p.2 = 0}) :=
        (measurableSet_eq_fun measurable_fst measurable_const).union
          (measurableSet_eq_fun measurable_snd measurable_const)
      rw [← Measure.map_apply Complex.equivRealProdCLM.continuous.measurable hms,
        map_equivRealProd_eq_smul]
      simp only [Measure.smul_apply]
      have hz1 : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = 0} = 0 := by
        have : {p : ℝ × ℝ | p.1 = 0} = ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by ext p; simp
        rw [this, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
      have hz2 : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.2 = 0} = 0 := by
        have : {p : ℝ × ℝ | p.2 = 0} = (Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by ext p; simp
        rw [this, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
      have hzu : (volume : Measure (ℝ × ℝ)) ({p : ℝ × ℝ | p.1 = 0} ∪ {p : ℝ × ℝ | p.2 = 0}) = 0 :=
        measure_mono_null Set.Subset.rfl (by rw [measure_union_null_iff]; exact ⟨hz1, hz2⟩)
      rw [hzu, smul_zero]
    rw [ae_iff]
    have hset : {u : ℂ | ¬ (u.re ≠ 0 ∧ u.im ≠ 0)} = {u : ℂ | u.re = 0 ∨ u.im = 0} := by
      ext u; simp only [Set.mem_ofPred_eq, not_and_or, not_not]
    rw [hset]
    exact h0
  filter_upwards [hne] with u ⟨hre, him⟩
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (fun h => hre (by simp [h]))
  have hlog_nn : 0 ≤ Real.log (1 + 1 / ‖u‖) := Real.log_nonneg (by linarith [div_nonneg zero_le_one hu.le])
  rw [Real.norm_of_nonneg (pow_nonneg hlog_nn 3)]
  have hg1_nn : 0 ≤ 8 * (g1 u.re * g1 u.im) := by
    apply mul_nonneg (by norm_num) (mul_nonneg _ _) <;>
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  have hg2_nn : 0 ≤ 4 * (g2 u.re * g2 u.im) := by
    dsimp [g2]; positivity
  by_cases hle : ‖u‖ ≤ 1
  · have hre_le : |u.re| ≤ 1 := le_trans (Complex.abs_re_le_norm u) hle
    have him_le : |u.im| ≤ 1 := le_trans (Complex.abs_im_le_norm u) hle
    have hre_mem : u.re ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hre_le
    have him_mem : u.im ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp him_le
    have h1 : Real.log (1 + 1 / ‖u‖) ≤ 2 * Real.sqrt (1 / ‖u‖) :=
      log_one_add_le_two_sqrt (by positivity)
    have h2 : (Real.log (1 + 1 / ‖u‖)) ^ 3 ≤ 8 * (‖u‖ ^ (-(3 : ℝ) / 2)) := by
      have h3 := pow_le_pow_left₀ hlog_nn h1 3
      calc (Real.log (1 + 1 / ‖u‖)) ^ 3 ≤ (2 * Real.sqrt (1 / ‖u‖)) ^ 3 := h3
        _ = 8 * (Real.sqrt (1 / ‖u‖)) ^ 3 := by ring
        _ = 8 * ‖u‖ ^ (-(3 : ℝ) / 2) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            one_div, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
          norm_num
    have ham : |u.re| * |u.im| ≤ ‖u‖ ^ 2 := by
      have hsq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [sq_nonneg (|u.re| - |u.im|), sq_abs u.re, sq_abs u.im]
    have h3 : ‖u‖ ^ (-(3 : ℝ) / 2) ≤ |u.re| ^ (-(3 : ℝ) / 4) * |u.im| ^ (-(3 : ℝ) / 4) := by
      have hpos_prod : 0 < |u.re| * |u.im| := mul_pos (abs_pos.mpr hre) (abs_pos.mpr him)
      calc ‖u‖ ^ (-(3 : ℝ) / 2) = (‖u‖ ^ 2) ^ (-(3 : ℝ) / 4) := by
            rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul hu.le]; norm_num
        _ ≤ (|u.re| * |u.im|) ^ (-(3 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_nonpos hpos_prod ham (by norm_num)
        _ = |u.re| ^ (-(3 : ℝ) / 4) * |u.im| ^ (-(3 : ℝ) / 4) :=
            Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
    have h4 : g1 u.re * g1 u.im = |u.re| ^ (-(3 : ℝ) / 4) * |u.im| ^ (-(3 : ℝ) / 4) := by
      simp [g1, Set.indicator_of_mem hre_mem, Set.indicator_of_mem him_mem]
    linarith
  · have hlt : 1 < ‖u‖ := not_le.mp hle
    have h1 : Real.log (1 + 1 / ‖u‖) ≤ 1 / ‖u‖ := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / ‖u‖ by positivity)
      linarith
    have h2 : (Real.log (1 + 1 / ‖u‖)) ^ 3 ≤ ‖u‖ ^ (-(3 : ℝ)) := by
      calc (Real.log (1 + 1 / ‖u‖)) ^ 3 ≤ (1 / ‖u‖) ^ 3 := pow_le_pow_left₀ hlog_nn h1 3
        _ = (‖u‖ ^ 3)⁻¹ := by rw [one_div, inv_pow]
        _ = ‖u‖ ^ (-(3 : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_neg hu.le]; norm_num
    have hsq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hge1 : 1 ≤ ‖u‖ ^ 2 := by nlinarith
    have h3 : (1 + u.re ^ 2) * (1 + u.im ^ 2) ≤ (2 * ‖u‖ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg u.re, sq_nonneg u.im]
    have h4 : ‖u‖ ^ (-(3 : ℝ)) ≤ 4 * (g2 u.re * g2 u.im) := by
      have h5 : (2 * ‖u‖ ^ 2) ^ (-(3 : ℝ) / 2) ≤ ((1 + u.re ^ 2) * (1 + u.im ^ 2)) ^ (-(3 : ℝ) / 4) := by
        calc (2 * ‖u‖ ^ 2) ^ (-(3 : ℝ) / 2) = ((2 * ‖u‖ ^ 2) ^ 2) ^ (-(3 : ℝ) / 4) := by
              rw [← Real.rpow_natCast (2 * ‖u‖ ^ 2) 2, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ ((1 + u.re ^ 2) * (1 + u.im ^ 2)) ^ (-(3 : ℝ) / 4) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by norm_num)
      have h6 : (2 * ‖u‖ ^ 2) ^ (-(3 : ℝ) / 2) = (2 : ℝ) ^ (-(3 : ℝ) / 2) * ‖u‖ ^ (-(3 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast ‖u‖ 2,
          ← Real.rpow_mul hu.le]
        norm_num
      have h7 : ((1 + u.re ^ 2) * (1 + u.im ^ 2)) ^ (-(3 : ℝ) / 4) = g2 u.re * g2 u.im := by
        dsimp [g2]; exact Real.mul_rpow (by positivity) (by positivity)
      rw [h6, h7] at h5
      have h8 : (4 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
        have : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
          have : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 : ℝ) / 2)]
        rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (by positivity) this
      have h9 : (4 : ℝ)⁻¹ * ‖u‖ ^ (-(3 : ℝ)) ≤ g2 u.re * g2 u.im :=
        le_trans (mul_le_mul_of_nonneg_right h8 (by positivity)) h5
      linarith
    linarith

lemma integrable_log_scaled (z : ℂ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun w : ℂ => (Real.log (1 + h / ‖z - w‖)) ^ 3) volume := by
  have h1 : Integrable (fun w : ℂ => (Real.log (1 + 1 / ‖(h⁻¹ : ℝ) • w‖)) ^ 3) volume :=
    integrable_log_one_add_inv_norm_cube.comp_smul (inv_ne_zero hh.ne')
  have h2 : Integrable (fun w : ℂ => (Real.log (1 + 1 / ‖(h⁻¹ : ℝ) • (z - w)‖)) ^ 3) volume :=
    h1.comp_sub_left z
  refine h2.congr (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  have : 1 / ‖(h⁻¹ : ℝ) • (z - w)‖ = h / ‖z - w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), one_div, mul_inv, inv_inv, div_eq_mul_inv]
  rw [this]

lemma integral_log_scaled (z : ℂ) {h : ℝ} (hh : 0 < h) :
    ∫ w : ℂ, (Real.log (1 + h / ‖z - w‖)) ^ 3 =
      h ^ 2 * ∫ u : ℂ, (Real.log (1 + 1 / ‖u‖)) ^ 3 := by
  have hrew : (fun w : ℂ => (Real.log (1 + h / ‖z - w‖)) ^ 3) =
      (fun w : ℂ => (Real.log (1 + 1 / ‖(h⁻¹ : ℝ) • (z - w)‖)) ^ 3) := by
    ext w
    have : 1 / ‖(h⁻¹ : ℝ) • (z - w)‖ = h / ‖z - w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), one_div, mul_inv, inv_inv, div_eq_mul_inv]
    rw [this]
  rw [hrew, integral_sub_left_eq_self (fun w : ℂ => (Real.log (1 + 1 / ‖(h⁻¹ : ℝ) • w‖)) ^ 3) volume z]
  rw [Measure.integral_comp_smul volume (fun u : ℂ => (Real.log (1 + 1 / ‖u‖)) ^ 3) h⁻¹]
  rw [Complex.finrank_real_complex, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg h), smul_eq_mul]

lemma memLp_log_scaled (z : ℂ) {h : ℝ} (hh : 0 < h) :
    MemLp (fun w : ℂ => Real.log (1 + h / ‖z - w‖)) 3 (volume.restrict OMA.S_mo_382918.unitDisk) := by
  have hint := (integrable_log_scaled z hh).integrableOn (s := OMA.S_mo_382918.unitDisk)
  have hmeas : AEStronglyMeasurable (fun w : ℂ => Real.log (1 + h / ‖z - w‖))
      (volume.restrict OMA.S_mo_382918.unitDisk) := by
    have : Measurable (fun w : ℂ => Real.log (1 + h / ‖z - w‖)) := by fun_prop
    exact this.aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have h3ne : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3top : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h3ne h3top]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hlt := hint.2
  rw [hasFiniteIntegral_iff_enorm] at hlt
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun w => ?_) hlt)
  have hnn : 0 ≤ Real.log (1 + h / ‖z - w‖) :=
    Real.log_nonneg (by linarith [div_nonneg hh.le (norm_nonneg (z - w))])
  rw [Real.enorm_eq_ofReal hnn, Real.enorm_eq_ofReal (pow_nonneg hnn 3)]
  rw [ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num : (0 : ℝ) ≤ 3)]
  rw [show (Real.log (1 + h / ‖z - w‖)) ^ (3 : ℝ) = (Real.log (1 + h / ‖z - w‖)) ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast _ 3]

lemma holder_conj_3_32 : Real.HolderConjugate (3 : ℝ) ((3 : ℝ) / 2) := by
  constructor <;> norm_num

lemma ofReal_three_halves : ENNReal.ofReal ((3 : ℝ) / 2) = (3 : ℝ≥0∞) / 2 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

lemma holder_triple_3_32 : ENNReal.HolderTriple (3 : ℝ≥0∞) ((3 : ℝ≥0∞) / 2) 1 := by
  constructor
  rw [← ofReal_three_halves]
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

lemma ae_ne_restrict_unitDisk (z : ℂ) :
    ∀ᵐ w : ℂ ∂(volume.restrict OMA.S_mo_382918.unitDisk), w ≠ z := by
  rw [ae_iff]
  have hset : {w : ℂ | ¬ w ≠ z} = {z} := by ext w; simp
  rw [hset, Measure.restrict_apply (measurableSet_singleton z)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton z)

lemma integrable_kernel_mul {g : ℂ → ℝ}
    (hg : MemLp g ((3 : ℝ≥0∞) / 2) (volume.restrict OMA.S_mo_382918.unitDisk))
    {z : ℂ} (hz : z ∈ OMA.S_mo_382918.unitDisk) :
    Integrable (fun w : ℂ => Real.log (‖z - w‖ / ‖1 - z * star w‖) * g w)
      (volume.restrict OMA.S_mo_382918.unitDisk) := by
  have : ENNReal.HolderTriple (3 : ℝ≥0∞) ((3 : ℝ≥0∞) / 2) 1 := holder_triple_3_32
  have hK : MemLp (fun w : ℂ => Real.log (‖z - w‖ / ‖1 - z * star w‖)) 3
      (volume.restrict OMA.S_mo_382918.unitDisk) := by
    have hdom := memLp_log_scaled z (by norm_num : (0 : ℝ) < 2)
    have hmeas : AEStronglyMeasurable (fun w : ℂ => Real.log (‖z - w‖ / ‖1 - z * star w‖))
        (volume.restrict OMA.S_mo_382918.unitDisk) := by
      have : Measurable (fun w : ℂ => Real.log (‖z - w‖ / ‖1 - z * star w‖)) := by fun_prop
      exact this.aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_ne_restrict_unitDisk z] with w hw hwz
    rw [Real.norm_eq_abs]
    exact kernel_abs_bound hz hw hwz
  exact hK.integrable_mul hg

end OMA.P_mo_382918

open MeasureTheory Metric Set OMA.P_mo_382918
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_382918.main := by
  intro g hg
  let μ := volume.restrict OMA.S_mo_382918.unitDisk
  let I₀ : ℝ := ∫ u : ℂ, (Real.log (1 + 1 / ‖u‖)) ^ 3
  have hI₀_nn : 0 ≤ I₀ :=
    integral_nonneg fun u => pow_nonneg (Real.log_nonneg (by linarith [div_nonneg zero_le_one (norm_nonneg u)])) 3
  let G : ℝ := (∫ w : ℂ, |g w| ^ ((3 : ℝ) / 2) ∂μ) ^ ((2 : ℝ) / 3)
  have hG_nn : 0 ≤ G := Real.rpow_nonneg (integral_nonneg fun w => by positivity) _
  let C_real : ℝ := 4 * Real.pi⁻¹ * I₀ ^ ((1 : ℝ) / 3) * G
  have hC_nn : 0 ≤ C_real := by
    have : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
    have : 0 ≤ I₀ ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hI₀_nn _
    positivity
  refine ⟨C_real.toNNReal, ?_⟩
  intro z₁ hz₁ z₂ hz₂
  rw [edist_dist, edist_dist]
  have hcoe : (C_real.toNNReal : ℝ≥0∞) = ENNReal.ofReal C_real := rfl
  rw [hcoe, ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := z₁) (y := z₂)) (by positivity), ← ENNReal.ofReal_mul hC_nn]
  apply ENNReal.ofReal_le_ofReal
  have hpow_coe : (((2 : ℝ≥0) / 3 : ℝ≥0) : ℝ) = (2 : ℝ) / 3 := by norm_num
  rw [hpow_coe]
  by_cases hzz : z₁ = z₂
  · subst hzz; simp [Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)]
  · have hh : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzz)
    have hdist : dist z₁ z₂ = ‖z₁ - z₂‖ := dist_eq_norm z₁ z₂
    rw [Real.dist_eq, hdist]
    have hint1 := integrable_kernel_mul hg hz₁
    have hint2 := integrable_kernel_mul hg hz₂
    have hsub : OMA.S_mo_382918.greenPotential g z₁ - OMA.S_mo_382918.greenPotential g z₂ =
        Real.pi⁻¹ * ∫ w, (Real.log (‖z₁ - w‖ / ‖1 - z₁ * star w‖) -
          Real.log (‖z₂ - w‖ / ‖1 - z₂ * star w‖)) * g w ∂μ := by
      dsimp only [OMA.S_mo_382918.greenPotential]
      rw [← mul_sub, ← integral_sub hint1 hint2]
      congr 1; apply integral_congr_ae; filter_upwards with w; ring
    rw [hsub, abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
    have : ENNReal.HolderTriple (3 : ℝ≥0∞) ((3 : ℝ≥0∞) / 2) 1 := holder_triple_3_32
    have hL1 := memLp_log_scaled z₁ hh
    have hL2 := memLp_log_scaled z₂ hh
    have hg_abs : MemLp (fun w => |g w|) ((3 : ℝ≥0∞) / 2) μ := hg.norm
    have hint_rhs1 : Integrable (fun w => Real.log (1 + ‖z₁ - z₂‖ / ‖z₁ - w‖) * |g w|) μ :=
      hL1.integrable_mul hg_abs
    have hint_rhs2 : Integrable (fun w => Real.log (1 + ‖z₁ - z₂‖ / ‖z₂ - w‖) * |g w|) μ :=
      hL2.integrable_mul hg_abs
    have hstep1 : |∫ w, (Real.log (‖z₁ - w‖ / ‖1 - z₁ * star w‖) -
        Real.log (‖z₂ - w‖ / ‖1 - z₂ * star w‖)) * g w ∂μ| ≤
        2 * (∫ w, Real.log (1 + ‖z₁ - z₂‖ / ‖z₁ - w‖) * |g w| ∂μ) +
        2 * (∫ w, Real.log (1 + ‖z₁ - z₂‖ / ‖z₂ - w‖) * |g w| ∂μ) := by
      calc |∫ w, (Real.log (‖z₁ - w‖ / ‖1 - z₁ * star w‖) -
              Real.log (‖z₂ - w‖ / ‖1 - z₂ * star w‖)) * g w ∂μ|
          ≤ ∫ w, |(Real.log (‖z₁ - w‖ / ‖1 - z₁ * star w‖) -
              Real.log (‖z₂ - w‖ / ‖1 - z₂ * star w‖)) * g w| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ w, (2 * (Real.log (1 + ‖z₁ - z₂‖ / ‖z₁ - w‖) * |g w|) +
              2 * (Real.log (1 + ‖z₁ - z₂‖ / ‖z₂ - w‖) * |g w|)) ∂μ := by
            apply integral_mono_ae
            · exact (hint1.sub hint2).congr (Filter.Eventually.of_forall fun w => by dsimp only [Pi.sub_apply]; ring) |>.abs
            · exact (hint_rhs1.const_mul 2).add (hint_rhs2.const_mul 2)
            · filter_upwards [ae_restrict_mem measurableSet_ball,
                ae_ne_restrict_unitDisk z₁, ae_ne_restrict_unitDisk z₂] with w hw hw₁ hw₂
              rw [abs_mul]
              have hk := kernel_diff_bound hz₁ hz₂ hw hw₁ hw₂
              nlinarith [abs_nonneg (g w)]
        _ = 2 * (∫ w, Real.log (1 + ‖z₁ - z₂‖ / ‖z₁ - w‖) * |g w| ∂μ) +
            2 * (∫ w, Real.log (1 + ‖z₁ - z₂‖ / ‖z₂ - w‖) * |g w| ∂μ) := by
            rw [integral_add (hint_rhs1.const_mul 2) (hint_rhs2.const_mul 2),
              integral_const_mul, integral_const_mul]
    have hbound_one : ∀ z : ℂ,
        ∫ w, Real.log (1 + ‖z₁ - z₂‖ / ‖z - w‖) * |g w| ∂μ ≤
          I₀ ^ ((1 : ℝ) / 3) * G * ‖z₁ - z₂‖ ^ ((2 : ℝ) / 3) := by
      intro z
      have hL := memLp_log_scaled z hh
      have hL_nn : 0 ≤ᵐ[μ] (fun w => Real.log (1 + ‖z₁ - z₂‖ / ‖z - w‖)) :=
        Filter.Eventually.of_forall fun w =>
          Real.log_nonneg (by linarith [div_nonneg hh.le (norm_nonneg (z - w))])
      have hg_nn : 0 ≤ᵐ[μ] (fun w => |g w|) := Filter.Eventually.of_forall fun w => abs_nonneg _
      have hL' : MemLp (fun w => Real.log (1 + ‖z₁ - z₂‖ / ‖z - w‖)) (ENNReal.ofReal 3) μ := by
        simpa using hL
      have hg' : MemLp (fun w => |g w|) (ENNReal.ofReal ((3 : ℝ) / 2)) μ := by
        simpa [ofReal_three_halves] using hg_abs
      have hH := integral_mul_le_Lp_mul_Lq_of_nonneg holder_conj_3_32 hL_nn hg_nn hL' hg'
      have h13 : (1 : ℝ) / ((3 : ℝ) / 2) = (2 : ℝ) / 3 := by norm_num
      rw [h13] at hH
      have hInt_le : ∫ w, (Real.log (1 + ‖z₁ - z₂‖ / ‖z - w‖)) ^ (3 : ℝ) ∂μ ≤
          ‖z₁ - z₂‖ ^ 2 * I₀ := by
        have hrew : (fun w : ℂ => (Real.log (1 + ‖z₁ - z₂‖ / ‖z - w‖)) ^ (3 : ℝ)) =
            (fun w : ℂ => (Real.log (1 + ‖z₁ - z₂‖ / ‖z - w‖)) ^ 3) := by
          ext w; exact Real.rpow_natCast _ 3
        rw [hrew, ← integral_log_scaled z hh]
        exact setIntegral_le_integral (integrable_log_scaled z hh)
          (Filter.Eventually.of_forall fun w =>
            pow_nonneg (Real.log_nonneg (by linarith [div_nonneg hh.le (norm_nonneg (z - w))])) 3)
      have hPow_le : (∫ w, (Real.log (1 + ‖z₁ - z₂‖ / ‖z - w‖)) ^ (3 : ℝ) ∂μ) ^ ((1 : ℝ) / 3) ≤
          (‖z₁ - z₂‖ ^ 2 * I₀) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (integral_nonneg fun w => Real.rpow_nonneg (Real.log_nonneg (by linarith [div_nonneg hh.le (norm_nonneg (z - w))])) _) hInt_le (by norm_num)
      have hPow_eq : (‖z₁ - z₂‖ ^ 2 * I₀) ^ ((1 : ℝ) / 3) =
          I₀ ^ ((1 : ℝ) / 3) * ‖z₁ - z₂‖ ^ ((2 : ℝ) / 3) := by
        rw [Real.mul_rpow (sq_nonneg _) hI₀_nn, ← Real.rpow_natCast ‖z₁ - z₂‖ 2,
          ← Real.rpow_mul hh.le]
        norm_num; ring
      calc ∫ w, Real.log (1 + ‖z₁ - z₂‖ / ‖z - w‖) * |g w| ∂μ
          ≤ (∫ w, (Real.log (1 + ‖z₁ - z₂‖ / ‖z - w‖)) ^ (3 : ℝ) ∂μ) ^ ((1 : ℝ) / 3) * G := hH
        _ ≤ (‖z₁ - z₂‖ ^ 2 * I₀) ^ ((1 : ℝ) / 3) * G :=
            mul_le_mul_of_nonneg_right hPow_le hG_nn
        _ = I₀ ^ ((1 : ℝ) / 3) * G * ‖z₁ - z₂‖ ^ ((2 : ℝ) / 3) := by rw [hPow_eq]; ring
    have hb1 := hbound_one z₁
    have hb2 := hbound_one z₂
    have hpi : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
    dsimp only [C_real]
    nlinarith
