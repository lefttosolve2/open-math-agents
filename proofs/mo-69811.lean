import OMAStatements.S_mo_69811

namespace OMA.S_mo_69811

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private abbrev splitEvent : Set ℝ := Iio (3 / 2 : ℝ)
private abbrev halfMass : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹

private theorem lower_prob : IsProbabilityMeasure lower := by
  constructor
  simp [lower, Measure.restrict_apply, Real.volume_Icc]

private theorem upper_prob : IsProbabilityMeasure upper := by
  constructor
  norm_num [upper, Measure.restrict_apply, Real.volume_Icc]

private theorem P_prob : IsProbabilityMeasure P := by
  let := lower_prob
  let := upper_prob
  constructor
  simp only [P, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private theorem lower_ac : lower ≪ volume := Measure.absolutelyContinuous_restrict

private theorem upper_ac : upper ≪ volume := Measure.absolutelyContinuous_restrict

private theorem P_ac : P ≪ volume := by
  intro A hA
  simp [P, lower_ac hA, upper_ac hA]

private theorem measurable_mark : Measurable mark :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

private theorem X_before {t : ℝ} (h : t < 1) : X t = fun _ => 0 :=
  funext fun w => by simp [X, h]

private theorem X_between {t : ℝ} (h : 1 ≤ t) (h' : t < 2) : X t = mark :=
  funext fun w => by simp [X, not_lt.mpr h, h']

private theorem X_after {t : ℝ} (h : 2 ≤ t) : X t = id :=
  funext fun w => by simp [X, not_lt.mpr h, show ¬ t < 1 by linarith]

private theorem measurable_X (t : ℝ) : Measurable (X t) := by
  by_cases h : t < 1
  · rw [X_before h]
    exact measurable_const
  · by_cases h' : t < 2
    · rw [X_between (le_of_not_gt h) h']
      exact measurable_mark
    · rw [X_after (le_of_not_gt h')]
      exact measurable_id

private theorem stable_right (t : ℝ) :
    ∃ u > t, ∀ s ∈ Ico t u, X s = X t := by
  by_cases h : t < 1
  · exact ⟨1, h, fun s hs => by ext w; simp [X, h, hs.2]⟩
  by_cases h' : t < 2
  · exact ⟨2, h', fun s hs => by ext w; simp [X, h, h', hs.2, not_lt.mpr (le_trans (le_of_not_gt h) hs.1)]⟩
  · exact ⟨t + 1, by linarith, fun s hs => by
      have h₂ : 2 ≤ s := le_trans (le_of_not_gt h') hs.1
      ext w
      simp [X, h, h', show ¬ s < 1 by linarith, not_lt.mpr h₂]⟩

private theorem paths (w t : ℝ) :
    ContinuousWithinAt (fun s => X s w) (Ici t) t ∧
      ∃ l, Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 l) := by
  constructor
  · obtain ⟨u, hu, hstable⟩ := stable_right t
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hu)] with s hs hs'
    exact (congrFun (hstable s ⟨hs, hs'⟩) w).symm
  · by_cases h : t ≤ 1
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [X, lt_of_lt_of_le (mem_Iio.mp hs) h]
    by_cases h' : t ≤ 2
    · refine ⟨mark w, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (lt_of_not_ge h)] with s hs
      simp [X, not_lt.mpr hs.1.le, lt_of_lt_of_le hs.2 h']
    · refine ⟨w, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (lt_of_not_ge h')] with s hs
      simp [X, show ¬ s < 1 by linarith [hs.1], not_lt.mpr hs.1.le]

private theorem observed_mono : Monotone observed := by
  intro s t hst
  unfold observed
  by_cases hs : s < 1
  · rw [X_before hs, MeasurableSpace.comap_const]
    exact bot_le
  by_cases ht : t < 2
  · rw [X_between (le_of_not_gt hs) (hst.trans_lt ht),
      X_between ((le_of_not_gt hs).trans hst) ht]
  · rw [X_after (le_of_not_gt ht), MeasurableSpace.comap_id]
    exact (measurable_X s).comap_le

private theorem history_eq (t : ℝ) : history t = observed t := by
  apply le_antisymm
  · exact iSup_le (fun s => observed_mono s.2)
  · exact le_iSup (fun s : Iic t => observed s) ⟨t, mem_Iic.mpr le_rfl⟩

private theorem right_eq (t : ℝ) : rightHistory t = observed t := by
  apply le_antisymm
  · obtain ⟨u, hu, hstable⟩ := stable_right t
    let s : Ioi t := ⟨(t + u) / 2, by change t < (t + u) / 2; linarith⟩
    have hs : (s : ℝ) ∈ Ico t u := by
      change t ≤ (t + u) / 2 ∧ (t + u) / 2 < u
      constructor <;> linarith
    calc
      rightHistory t ≤ history s := iInf_le _ s
      _ = observed s := history_eq _
      _ = observed t := by unfold observed; rw [hstable s hs]
  · apply le_iInf
    intro s
    rw [history_eq]
    exact observed_mono s.2.le

private theorem restrict_lower (A : Set ℝ) (h : A ⊆ splitEvent) : upper.restrict A = 0 := by
  rw [Measure.restrict_eq_zero, upper, Measure.restrict_apply' measurableSet_Icc]
  have he : A ∩ Icc (2 : ℝ) 3 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact not_lt_of_ge hw.2.1 ((mem_Iio.mp (h hw.1)).trans (by norm_num))
  rw [he, measure_empty]

private theorem restrict_upper (A : Set ℝ) (h : A ⊆ splitEventᶜ) : lower.restrict A = 0 := by
  rw [Measure.restrict_eq_zero, lower, Measure.restrict_apply' measurableSet_Icc]
  have he : A ∩ Icc (0 : ℝ) 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact (h hw.1) (mem_Iio.mpr (hw.2.2.trans_lt (by norm_num)))
  rw [he, measure_empty]

private theorem restrict_P_lower : P.restrict splitEvent = halfMass • lower := by
  rw [P, Measure.restrict_smul, Measure.restrict_add, restrict_lower splitEvent Subset.rfl, add_zero]
  congr 1
  unfold lower
  rw [Measure.restrict_restrict measurableSet_Iio, inter_eq_right.mpr]
  intro w hw
  exact mem_Iio.mpr (by linarith [hw.2])

private theorem restrict_P_upper : P.restrict splitEventᶜ = halfMass • upper := by
  rw [P, Measure.restrict_smul, Measure.restrict_add, restrict_upper splitEventᶜ Subset.rfl, zero_add]
  congr 1
  unfold upper
  rw [Measure.restrict_restrict measurableSet_Iio.compl, inter_eq_right.mpr]
  intro w hw
  change ¬ w < (3 / 2 : ℝ)
  linarith [hw.1]

private noncomputable def observedLaw (t x : ℝ) : Measure ℝ :=
  if t < 1 then P else if t < 2 then (if x = 0 then lower else upper) else Measure.dirac x

private noncomputable def kernel (t w : ℝ) : Measure ℝ := observedLaw t (X t w)

private theorem before_formula {t : ℝ} (h : t < 1) (w : ℝ) : kernel t w = P := by
  simp [kernel, observedLaw, h]

private theorem between_formula {t : ℝ} (h : 1 ≤ t) (h' : t < 2) (w : ℝ) :
    kernel t w = if w ∈ splitEvent then lower else upper := by
  by_cases hw : w < (3 / 2 : ℝ)
  · simp [kernel, observedLaw, X, mark, not_lt.mpr h, h', hw]
  · simp [kernel, observedLaw, X, mark, not_lt.mpr h, h', hw]

private theorem after_formula {t : ℝ} (h : 2 ≤ t) (w : ℝ) :
    kernel t w = Measure.dirac w := by
  simp [kernel, observedLaw, X, not_lt.mpr h, show ¬ t < 1 by linarith]

private theorem observedLaw_prob (t x : ℝ) : IsProbabilityMeasure (observedLaw t x) := by
  unfold observedLaw
  split_ifs
  · exact P_prob
  · exact lower_prob
  · exact upper_prob
  · infer_instance

private theorem measurable_observedLaw (t : ℝ) : Measurable (observedLaw t) := by
  unfold observedLaw
  split_ifs with h h'
  · exact measurable_const
  · exact Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  · exact Measure.measurable_dirac

private theorem lower_identity {t : ℝ} (h : 1 ≤ t) (h' : t < 2) {B : Set ℝ}
    (hB : MeasurableSet B) : (∫⁻ w in splitEvent, kernel t w B ∂P) = P (splitEvent ∩ B) := by
  have hE : ∀ w ∈ splitEvent, kernel t w B = lower B := by
    intro w hw
    rw [between_formula h h', if_pos hw]
  let := lower_prob
  rw [setLIntegral_congr_fun measurableSet_Iio hE, inter_comm, ← Measure.restrict_apply hB,
    restrict_P_lower, lintegral_smul_measure, lintegral_const, measure_univ, mul_one,
    Measure.smul_apply, smul_eq_mul]

private theorem upper_identity {t : ℝ} (h : 1 ≤ t) (h' : t < 2) {B : Set ℝ}
    (hB : MeasurableSet B) : (∫⁻ w in splitEventᶜ, kernel t w B ∂P) = P (splitEventᶜ ∩ B) := by
  have hE : ∀ w ∈ splitEventᶜ, kernel t w B = upper B := by
    intro w hw
    rw [between_formula h h', if_neg hw]
  let := upper_prob
  rw [setLIntegral_congr_fun measurableSet_Iio.compl hE, inter_comm, ← Measure.restrict_apply hB,
    restrict_P_upper, lintegral_smul_measure, lintegral_const, measure_univ, mul_one,
    Measure.smul_apply, smul_eq_mul]

-- Between the two jump times the observation separates the two support intervals.
private theorem raw_identity (t : ℝ) (A B : Set ℝ) (hA : MeasurableSet[observed t] A)
    (hB : MeasurableSet B) : (∫⁻ w in A, kernel t w B ∂P) = P (A ∩ B) := by
  let := P_prob
  obtain ⟨D, hD, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  by_cases ht : t < 1
  · by_cases hd : (0 : ℝ) ∈ D
    · rw [show X t ⁻¹' D = univ by ext w; simp [X, ht, hd]]
      simp [before_formula ht, lintegral_const]
    · rw [show X t ⁻¹' D = ∅ by ext w; simp [X, ht, hd]]
      simp
  by_cases ht' : t < 2
  · have hl := lower_identity (le_of_not_gt ht) ht' hB
    have hu := upper_identity (le_of_not_gt ht) ht' hB
    by_cases h0 : (0 : ℝ) ∈ D <;> by_cases h1 : (1 : ℝ) ∈ D
    · have he : X t ⁻¹' D = univ := by
        ext w
        by_cases hw : w < (3 / 2 : ℝ) <;> simp [X, ht, ht', mark, hw, h0, h1]
      rw [he, Measure.restrict_univ, univ_inter, ← lintegral_add_compl _ measurableSet_Iio,
        hl, hu, inter_comm splitEvent B, ← sdiff_eq_compl_inter,
        measure_inter_add_sdiff _ measurableSet_Iio]
    · have he : X t ⁻¹' D = splitEvent := by
        ext w
        by_cases hw : w < (3 / 2 : ℝ) <;> simp [X, ht, ht', mark, hw, h0, h1]
      simpa only [he] using hl
    · have he : X t ⁻¹' D = splitEventᶜ := by
        ext w
        by_cases hw : w < (3 / 2 : ℝ) <;> simp [X, ht, ht', mark, hw, h0, h1, le_of_not_gt]
      simpa only [he] using hu
    · have he : X t ⁻¹' D = ∅ := by
        ext w
        by_cases hw : w < (3 / 2 : ℝ) <;> simp [X, ht, ht', mark, hw, h0, h1]
      simp [he]
  · have he (w : ℝ) : kernel t w B = B.indicator (1 : ℝ → ℝ≥0∞) w := by
      rw [after_formula (le_of_not_gt ht'), Measure.dirac_apply' _ hB]
    rw [show X t ⁻¹' D = D by ext w; simp [X, ht, ht']]
    simp_rw [he]
    rw [lintegral_indicator_one hB, Measure.restrict_apply hB, inter_comm]

private theorem terminal : X 2 = id := X_after le_rfl

private theorem valid_kernel : ConditioningLaw kernel := by
  refine ⟨fun t w => observedLaw_prob t (X t w), fun t =>
    ⟨observedLaw t, measurable_observedLaw t, observedLaw_prob t, EventuallyEq.rfl⟩, ?_⟩
  intro t A B hA hB
  obtain ⟨D, hD, hAD⟩ := hA
  rw [right_eq] at hD
  have he : (A ∩ B : Set ℝ) =ᵐ[P] (D ∩ B : Set ℝ) := hAD.inter (ae_eq_refl B)
  rw [terminal, preimage_id, setLIntegral_congr hAD, measure_congr he]
  exact raw_identity t D B hD hB

private theorem distribution_unique (t : ℝ) (L K : ℝ → ℝ → Measure ℝ)
    (hL : ConditioningLaw L) (hK : ConditioningLaw K) : L t =ᵐ[P] K t := by
  let := P_prob
  -- The conditioning identities identify the joint measure on measurable rectangles.
  have matches_condDistrib (L : ℝ → ℝ → Measure ℝ) (hL : ConditioningLaw L) :
      L t =ᵐ[P] ProbabilityTheory.condDistrib (X 2) (X t) P ∘ X t := by
    obtain ⟨k, hk, hk_prob, hk_eq⟩ := hL.2.1 t
    let κ : ProbabilityTheory.Kernel ℝ ℝ := ⟨k, hk⟩
    let : IsMarkovKernel κ := ⟨hk_prob⟩
    have hp : P.map (fun w => (X t w, X 2 w)) = (P.map (X t)).compProd κ := by
      have hm := (measurable_X t).prodMk (measurable_X 2)
      apply Measure.ext_prod
      intro A B hA hB
      rw [Measure.map_apply hm (hA.prod hB), Measure.compProd_apply_prod hA hB,
        setLIntegral_map hA (κ.measurable_coe hB) (measurable_X t)]
      have hAug : AugmentedEvent t (X t ⁻¹' A) := by
        refine ⟨_, ?_, EventuallyEq.rfl⟩
        rw [right_eq]
        exact MeasurableSpace.measurableSet_comap.mpr ⟨A, hA, rfl⟩
      have he : (fun w => κ (X t w) B) =ᵐ[P.restrict (X t ⁻¹' A)]
          (fun w => L t w B) := by
        filter_upwards [ae_restrict_of_ae hk_eq] with w hw
        exact (congrArg (fun μ : Measure ℝ => μ B) hw).symm
      rw [lintegral_congr_ae he, hL.2.2 t _ B hAug hB]
      rfl
    have he := ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      (measurable_X t) (measurable_X 2) hp
    have hcomp : ProbabilityTheory.condDistrib (X 2) (X t) P ∘ X t =ᵐ[P] k ∘ X t :=
      ae_of_ae_map (measurable_X t).aemeasurable he
    exact hk_eq.trans hcomp.symm

  exact (matches_condDistrib L hL).trans (matches_condDistrib K hK).symm

private theorem continuous_test : Continuous test := by
  unfold test
  fun_prop

private theorem test_range (x : ℝ) : test x ∈ Icc 0 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem test_lower : (∫ x, test x ∂lower) = 0 := by
  have he : test =ᵐ[lower] fun _ => 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))] with x hx
    have hz : x - 1 ≤ 0 := by linarith [hx.2]
    simp [test, min_eq_right (show x - 1 ≤ 1 by linarith), max_eq_left hz]
  rw [integral_congr_ae he]
  simp

private theorem test_upper : (∫ x, test x ∂upper) = 1 := by
  let := upper_prob
  have he : test =ᵐ[upper] fun _ => 1 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := (2 : ℝ)) (b := 3))] with x hx
    simp [test, min_eq_left (show 1 ≤ x - 1 by linarith [hx.1])]
  rw [integral_congr_ae he]
  simp

private theorem test_P : (∫ x, test x ∂P) = 1 / 2 := by
  let := lower_prob
  let := upper_prob
  have bounded : ∀ x, ‖test x‖ ≤ 1 := fun x =>
    (Real.norm_of_nonneg (test_range x).1).trans_le (test_range x).2
  have integrable_test (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable test μ :=
    Integrable.of_bound continuous_test.aestronglyMeasurable 1 (Eventually.of_forall bounded)
  rw [P, integral_smul_measure, integral_add_measure (integrable_test lower)
    (integrable_test upper), test_lower, test_upper]
  norm_num

private def approach (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)

private theorem approach_lt (n : ℕ) : approach n < 1 := by
  unfold approach
  have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

private theorem approach_lim : Tendsto approach atTop (𝓝 1) := by
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  change Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
  simpa using hconst.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem approach_in_interval (n : ℕ) : approach n ∈ Icc (0 : ℝ) 2 := by
  refine ⟨?_, (approach_lt n).le.trans (by norm_num)⟩
  unfold approach
  apply sub_nonneg.mpr
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))

private theorem no_continuous_version (L : ℝ → ℝ → Measure ℝ)
    (hL : ∀ t < (2 : ℝ), ∀ᵐ w ∂P, L t w = kernel t w) :
    ∀ᵐ w ∂P, ¬ ContinuousWithinAt (fun t => ∫ x, test x ∂L t w) (Icc 0 2) 1 := by
  have hl (n : ℕ) : ∀ᵐ w ∂P, L (approach n) w = kernel (approach n) w :=
    hL _ ((approach_lt n).trans (by norm_num))
  -- Only countably many times are needed to detect the jump.
  filter_upwards [ae_all_iff.mpr hl, hL 1 (by norm_num)] with w hw h₁
  intro hcont
  have ha : Tendsto approach atTop (𝓝[Icc 0 2] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨approach_lim, Eventually.of_forall approach_in_interval⟩
  have ht : Tendsto (fun n => ∫ x, test x ∂L (approach n) w) atTop
      (𝓝 (∫ x, test x ∂L 1 w)) := hcont.tendsto.comp ha
  have hconst (n : ℕ) : (∫ x, test x ∂L (approach n) w) = 1 / 2 := by
    rw [hw n, before_formula (approach_lt n), test_P]
  simp_rw [hconst] at ht
  have he := tendsto_nhds_unique ht tendsto_const_nhds
  rw [h₁, between_formula le_rfl (by norm_num)] at he
  split_ifs at he
  · rw [test_lower] at he
    norm_num at he
  · rw [test_upper] at he
    norm_num at he

theorem solve : type_of% @main := by
  refine ⟨P_prob, ?_, measurable_X, paths, right_eq, continuous_test, test_range,
    kernel, valid_kernel, ?_, ?_⟩
  · rw [terminal, Measure.map_id]
    exact P_ac
  · intro t ht
    refine ⟨observedLaw t, measurable_observedLaw t, rfl, fun x => ?_⟩
    unfold observedLaw
    split_ifs
    · exact P_ac
    · exact lower_ac
    · exact upper_ac
  · intro L hL
    exact no_continuous_version L (fun t _ => distribution_unique t L kernel hL valid_kernel)

end

end OMA.S_mo_69811

theorem OMA.solution : type_of% @OMA.S_mo_69811.main := OMA.S_mo_69811.solve
