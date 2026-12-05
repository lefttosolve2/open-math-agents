import OMAStatements.S_mo_341680

open MeasureTheory Set Filter OMA.S_mo_341680
open scoped ENNReal

private theorem support_bound (n a b : ℕ) {r : ℕ} (hr : r ∈ (maxGapLaw n a b).support) :
    r ≤ max a b := by
  induction n generalizing a b r with
  | zero =>
    simp [maxGapLaw] at hr
    omega
  | succ n ih =>
    rw [maxGapLaw, PMF.mem_support_bind_iff] at hr
    obtain ⟨ij, _, hij⟩ := hr
    obtain ⟨k, hk, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hij
    have hi : (ij.1 : ℕ) ≤ a := Nat.le_of_lt_succ ij.1.isLt
    have hj : (ij.2 : ℕ) ≤ b := Nat.le_of_lt_succ ij.2.isLt
    exact max_le (max_le ((Nat.sub_le ..).trans (hi.trans (le_max_left ..)))
      ((Nat.sub_le ..).trans (hj.trans (le_max_right ..))))
      ((ih _ _ hk).trans (max_le_max hi hj))

private theorem support_zero (n a b : ℕ) : 0 ∈ (maxGapLaw n a b).support := by
  induction n generalizing a b with
  | zero => simp [maxGapLaw]
  | succ n ih =>
    rw [maxGapLaw, PMF.mem_support_bind_iff]
    refine ⟨(0, 0), ?_, (PMF.mem_support_map_iff _ _ _).mpr ⟨0, ih _ _, ?_⟩⟩
    · simp
    · simp [gap]

theorem OMA.solution : type_of% @OMA.S_mo_341680.main := by
  intro n a b t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [gapCDF, maxGapLaw, PMF.toMeasure_pure]
  · simp only [gapCDF, maxGapLaw, PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete,
      tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    apply Finset.sum_congr rfl
    intro ij _
    congr 1
    rw [PMF.toMeasure_map_apply _ _ _ (by fun_prop) MeasurableSet.of_discrete]
    split_ifs with h
    · congr 1
      ext r
      simp [h]
    · have hz : (fun r => max (gap ij.1 ij.2) r) ⁻¹' Iic t = ∅ := by
        ext r
        simp [h]
      simp [hz]
  · intro z
    unfold gapCDF
    congr 1
    ext r
    by_cases hr : r = 0
    · simp [hr, extendedLog]
    · have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
      change extendedLog r ≤ (z : EReal) ↔ r ≤ ⌊Real.exp z⌋₊
      rw [extendedLog, if_neg hr, EReal.coe_le_coe_iff, Real.log_le_iff_le_exp hrpos,
        Nat.le_floor_iff (Real.exp_nonneg _)]
  · let p := maxGapLaw (n + 1) a b
    let μ := p.toMeasure
    let C := ENNReal.ofReal (Real.log (max a b + 1 : ℕ))
    have hfin : (∫⁻ r, (extendedLog r).toENNReal ∂μ) < ⊤ := by
      have hae : ∀ᵐ r ∂μ, r ≤ max a b := by
        change Iic (max a b) ∈ ae μ
        rw [mem_ae_iff_prob_eq_one MeasurableSet.of_discrete]
        exact (p.toMeasure_apply_eq_one_iff MeasurableSet.of_discrete).2
          (fun _ hr => support_bound (n + 1) a b hr)
      have hle : (∫⁻ r, (extendedLog r).toENNReal ∂μ) ≤ ∫⁻ _, C ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hae] with r hr
        by_cases h : r = 0
        · simp [extendedLog, h]
        · have hpos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
          have hval : (r : ℝ) ≤ (max a b + 1 : ℕ) := by exact_mod_cast hr.trans (Nat.le_succ _)
          simpa [C, extendedLog, h] using ENNReal.ofReal_le_ofReal (Real.log_le_log hpos hval)
      exact hle.trans_lt (by simp [C, μ])
    have hzero : μ {0} ≠ 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact (PMF.mem_support_iff _ _).mp (support_zero (n + 1) a b)
    have hneg : (∫⁻ r, (-extendedLog r).toENNReal ∂μ) = ⊤ := by
      apply top_unique
      calc
        ⊤ = ∫⁻ r, ({0} : Set ℕ).indicator (fun _ => (⊤ : ℝ≥0∞)) r ∂μ := by
          rw [lintegral_indicator_const (measurableSet_singleton _), ENNReal.top_mul hzero]
        _ ≤ _ := by
          apply lintegral_mono
          intro r
          by_cases h : r = 0 <;> simp [h, extendedLog]
    exact ⟨hfin, by rw [hneg]; exact EReal.sub_top _⟩
