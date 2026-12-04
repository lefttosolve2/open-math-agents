import OMAStatements.S_mo_184217

open MeasureTheory ProbabilityTheory Filter Set Function OMA.S_mo_184217
open scoped Topology ENNReal

namespace OMA.X_mo_184217

theorem cdf_measurable (a : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (densityCDF a f) := by
  have hSet : MeasurableSet {z : ℝ × ℝ | a < z.2 ∧ z.2 ≤ z.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
  have hm : Measurable (fun z : ℝ × ℝ => (Ioc a z.1).indicator f z.2) := by
    exact (hf.comp measurable_snd).indicator hSet
  have hint := hm.stronglyMeasurable.integral_prod_right' (ν := volume)
  unfold densityCDF
  simpa only [integral_indicator measurableSet_Ioc] using hint.measurable

theorem ratio_measurable (a : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (densityRatio a f) :=
  (cdf_measurable a hf).div hf

theorem cdf_pos {a b t : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Icc a b))
    (hpos : ∀ x ∈ Ioc a b, 0 < f x) (hat : a < t) (htb : t ≤ b) :
    0 < densityCDF a f t := by
  have hsub : Ioc a t ⊆ Ioc a b := fun _ hx => ⟨hx.1, hx.2.trans htb⟩
  unfold densityCDF
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have h : support f ∩ Ioc a t = Ioc a t :=
      inter_eq_right.mpr (fun x hx => (hpos x (hsub hx)).ne')
    rw [h, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hat)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with x hx
    exact (hpos x (hsub hx)).le
  · exact hf.mono_set (fun x hx => ⟨hx.1.le, hx.2.trans htb⟩)

theorem cdf_le {a b u t : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Icc a b))
    (hpos : ∀ x ∈ Ioc a b, 0 < f x) (hut : u ≤ t) (htb : t ≤ b) :
    densityCDF a f u ≤ densityCDF a f t := by
  have hint : IntegrableOn f (Ioc a t) :=
    hf.mono_set (fun x hx => ⟨hx.1.le, hx.2.trans htb⟩)
  refine setIntegral_mono_set hint ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with x hx
    exact (hpos x ⟨hx.1, hx.2.trans htb⟩).le
  · exact Eventually.of_forall fun x hx => ⟨hx.1, hx.2.trans hut⟩

theorem densityRatio_at_left (a : ℝ) (f : ℝ → ℝ) : densityRatio a f a = 0 := by
  simp [densityRatio, densityCDF]

/-- A positive lower bound on the ratio would force the integral of the density
on a short interval to be smaller than itself. -/
theorem exists_ratio_lt {a b ε : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : IntegrableOn f (Icc a b)) (hpos : ∀ x ∈ Ioc a b, 0 < f x)
    (hε : 0 < ε) : ∃ t ∈ Ioc a b, densityRatio a f t < ε := by
  by_contra! hlarge
  let t := min b (a + ε / 2)
  have ht : a < t := lt_min hab (by linarith)
  have htb : t ≤ b := min_le_left _ _
  have hdist : t - a < ε := by
    have ht' : t ≤ a + ε / 2 := min_le_right _ _
    linarith
  have hF := cdf_pos hf hpos ht htb
  have hfInt : IntegrableOn f (Ioc a t) := hf.mono_set (fun _ hx => ⟨hx.1.le, hx.2.trans htb⟩)
  have hBound : densityCDF a f t ≤ ∫ _ in Ioc a t, densityCDF a f t / ε := by
    refine setIntegral_mono_on hfInt (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
      (fun x hx => ?_)
    have hx' : x ∈ Ioc a b := ⟨hx.1, hx.2.trans htb⟩
    have hRatio : ε ≤ densityCDF a f x / f x := hlarge x hx'
    have hFle := cdf_le hf hpos hx.2 htb
    exact (le_div_iff₀ hε).2 <| by
      rw [mul_comm]
      exact ((le_div_iff₀ (hpos x hx')).1 hRatio).trans hFle
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.le)] at hBound
  have hStrict := mul_lt_mul_of_pos_right hdist (div_pos hF hε)
  rw [mul_div_cancel₀ _ hε.ne'] at hStrict
  exact (not_lt_of_ge hBound) hStrict

theorem ratio_order_limit {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : IntegrableOn f (Icc a b)) (hpos : ∀ x ∈ Ioc a b, 0 < f x)
    (hmono : MonotoneOn (densityRatio a f) (Icc a b))
    {q : ℕ → ℝ} (hq : ∀ n, q n ∈ Icc a b)
    (hlim : Tendsto q atTop (𝓝 a)) :
    Tendsto (fun n => densityRatio a f (q n)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    exact Eventually.of_forall fun n => hx.trans_le <| by
      rw [← densityRatio_at_left a f]
      exact hmono ⟨le_rfl, hab.le⟩ (hq n) (hq n).1
  · intro ε hε
    obtain ⟨t, ht, hsmall⟩ := exists_ratio_lt hab hf hpos hε
    filter_upwards [(tendsto_order.1 hlim).2 t ht.1] with n hn
    exact (hmono (hq n) ⟨ht.1.le, ht.2⟩ hn.le).trans_lt hsmall

theorem order_mem {Ω : Type} {c : ℕ → Ω → ℝ} {a b : ℝ} {ω : Ω}
    (hc : ∀ i, c i ω ∈ Icc a b) (n : ℕ) (j : Fin 3) :
    orderStat c n j ω ∈ Icc a b := by
  classical
  unfold orderStat
  constructor
  · apply Finset.le_inf'
    intro e _
    exact (hc (e 0).val).1.trans (Finset.le_sup' (fun i => c (e i).val ω) (Finset.mem_univ (0 : Fin (j.val + 1))))
  · apply (Finset.inf'_le _ (Finset.mem_univ
      (Fin.castLEEmb (show j.val + 1 ≤ n + 3 by omega)))).trans
    exact Finset.sup'_le _ _ (fun i _ => (hc _).2)

theorem order_le_of_embedding {Ω : Type} {c : ℕ → Ω → ℝ} {ω : Ω} {t : ℝ}
    (n : ℕ) (j : Fin 3) (e : Fin (j.val + 1) ↪ Fin (n + 3))
    (he : ∀ i, c (e i).val ω ≤ t) : orderStat c n j ω ≤ t := by
  classical
  unfold orderStat
  exact (Finset.inf'_le _ (Finset.mem_univ e)).trans (Finset.sup'_le _ _ (fun i _ => he i))

theorem order_measurable {Ω : Type} [MeasurableSpace Ω]
    {c : ℕ → Ω → ℝ} (hc : ∀ i, Measurable (c i)) (n : ℕ) (j : Fin 3) :
    Measurable (orderStat c n j) := by
  classical
  have hp : (Finset.univ : Finset (Fin (j.val + 1) ↪ Fin (n + 3))).Nonempty :=
    ⟨Fin.castLEEmb (show j.val + 1 ≤ n + 3 by omega), Finset.mem_univ _⟩
  have hm : Measurable (Finset.univ.inf' hp (fun e : Fin (j.val + 1) ↪ Fin (n + 3) =>
      (Finset.univ : Finset (Fin (j.val + 1))).sup' Finset.univ_nonempty (fun i => c (e i).val))) :=
    Finset.inf'_induction hp _ (fun _ h₁ _ h₂ => h₁.inf h₂)
      (fun e _ => Finset.measurable_sup' _ (fun i _ => hc (e i).val))
  convert hm using 1
  funext ω
  simp only [orderStat, Finset.inf'_apply, Finset.sup'_apply]

section Samples

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {a b : ℝ} {f : ℝ → ℝ} {c : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem samples_mem (hc : ∀ i, Measurable (c i))
    (hlaw : ∀ i, Measure.map (c i) μ =
      (volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (f x))) :
    ∀ᵐ ω ∂μ, ∀ i, c i ω ∈ Icc a b := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  change μ ((c i ⁻¹' Icc a b)ᶜ) = 0
  rw [← preimage_compl, ← Measure.map_apply (hc i) measurableSet_Icc.compl, hlaw i,
    withDensity_apply _ measurableSet_Icc.compl, Measure.restrict_restrict measurableSet_Icc.compl,
    compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

theorem law_below_pos {t : ℝ} (hat : a < t) (htb : t ≤ b)
    (hf : IntegrableOn f (Icc a b)) (hpos : ∀ x ∈ Ioc a b, 0 < f x) :
    0 < ((volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (f x))) (Iic t) := by
  have hsub : Ioc a t ⊆ Icc a b := fun x hx => ⟨hx.1.le, hx.2.trans htb⟩
  have hI : IntegrableOn f (Ioc a t) := hf.mono_set hsub
  have h₀ : 0 ≤ᵐ[volume.restrict (Ioc a t)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with x hx
    exact (hpos x ⟨hx.1, hx.2.trans htb⟩).le
  refine (ENNReal.ofReal_pos.mpr (cdf_pos hf hpos hat htb)).trans_le ?_
  calc
    ENNReal.ofReal (densityCDF a f t) =
        ((volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (f x))) (Ioc a t) := by
      rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub,
        ← ofReal_integral_eq_lintegral_ofReal hI h₀]
      rfl
    _ ≤ _ := measure_mono (fun _ hx => hx.2)

theorem samples_frequently (hc : ∀ i, Measurable (c i)) (hInd : iIndepFun c μ)
    (hlaw : ∀ i, Measure.map (c i) μ =
      (volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (f x)))
    (hf : IntegrableOn f (Icc a b)) (hpos : ∀ x ∈ Ioc a b, 0 < f x)
    {t : ℝ} (hat : a < t) (htb : t ≤ b) :
    ∀ᵐ ω ∂μ, ∃ᶠ i in atTop, c i ω ≤ t := by
  let s : ℕ → Set Ω := fun i => c i ⁻¹' Iic t
  have hsm : ∀ i, MeasurableSet (s i) := fun i => (hc i) measurableSet_Iic
  have hsi : iIndepSet s μ := by
    apply (iIndepSet_iff_meas_biInter hsm).2
    intro K
    exact hInd.measure_inter_preimage_eq_mul K (sets := fun _ => Iic t) (fun _ _ => measurableSet_Iic)
  have hp := law_below_pos hat htb hf hpos
  have hμ (i : ℕ) : μ (s i) =
      ((volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (f x))) (Iic t) := by
    unfold s
    rw [← Measure.map_apply (hc i) measurableSet_Iic, hlaw i]
  have hprob : μ (limsup s atTop) = 1 := by
    refine measure_limsup_eq_one hsm hsi ?_
    simp_rw [hμ]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hp.ne'
  have hAE : limsup s atTop ∈ ae μ := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hsm)).2 hprob
  filter_upwards [hAE] with ω hω
  have h : ∃ᶠ i in atTop, ω ∈ s i := mem_limsup_iff_frequently_mem.mp hω
  exact h

theorem order_tendsto (hab : a < b) (hc : ∀ i, Measurable (c i)) (hInd : iIndepFun c μ)
    (hlaw : ∀ i, Measure.map (c i) μ =
      (volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (f x)))
    (hf : IntegrableOn f (Icc a b)) (hpos : ∀ x ∈ Ioc a b, 0 < f x) :
    ∀ᵐ ω ∂μ, ∀ j : Fin 3, Tendsto (fun n => orderStat c n j ω) atTop (𝓝 a) := by
  have hrat : ∀ᵐ ω ∂μ, ∀ t : ℚ, a < (t : ℝ) → (t : ℝ) < b → ∃ᶠ i in atTop, c i ω ≤ (t : ℝ) := by
    rw [ae_all_iff]
    intro t
    by_cases ht : a < (t : ℝ) ∧ (t : ℝ) < b
    · exact (samples_frequently hc hInd hlaw hf hpos ht.1 ht.2.le).mono (fun _ h _ _ => h)
    · exact .of_forall fun ω h₁ h₂ => (ht ⟨h₁, h₂⟩).elim
  filter_upwards [samples_mem hc hlaw, hrat] with ω hsupp hhit j
  apply tendsto_order.2
  constructor
  · intro x hx
    exact .of_forall fun n => hx.trans_le (order_mem hsupp n j).1
  · intro x hx
    obtain ⟨t, hat, htx⟩ := exists_rat_btwn (lt_min hab hx)
    obtain ⟨φ, hφ, hh⟩ := extraction_of_frequently_atTop (hhit t hat (htx.trans_le (min_le_left _ _)))
    filter_upwards [eventually_ge_atTop (φ 2)] with n hn
    let e : Fin (j.val + 1) ↪ Fin (n + 3) :=
      ⟨fun i => ⟨φ i.val, by
          have hi : i.val ≤ 2 := by omega
          exact lt_of_le_of_lt ((hφ.monotone hi).trans hn) (by omega)⟩,
        fun i j h => Fin.ext (hφ.injective (congrArg Fin.val h))⟩
    exact (order_le_of_embedding n j e (fun i => hh i.val)).trans_lt
      (htx.trans_le (min_le_right _ _))

end Samples

noncomputable def adjusted (a r : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - t / r - densityRatio a f t / r

noncomputable def combined (θ s₀ s₁ : ℝ) : ℝ :=
  (1 + θ) * s₀ ^ 2 / 2 + (max 0 (s₁ - θ * s₀)) ^ 2 / (2 * (1 - θ))

theorem combined_measurable (θ : ℝ) : Measurable (fun s : ℝ × ℝ => combined θ s.1 s.2) := by
  unfold combined
  fun_prop

theorem combined_continuous (θ : ℝ) : Continuous (fun s : ℝ × ℝ => combined θ s.1 s.2) := by
  unfold combined
  fun_prop

theorem adjusted_measurable {a r : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (adjusted a r f) :=
  (measurable_const.sub (measurable_id.div_const r)).sub ((ratio_measurable a hf).div_const r)

theorem X_meas {Ω : Type} [MeasurableSpace Ω] {r : ℝ} {c : ℕ → Ω → ℝ}
    (hc : ∀ i, Measurable (c i)) (n : ℕ) : Measurable (X r c n) :=
  (measurable_const.sub ((order_measurable hc n 2).div_const r)).pow_const 2

theorem Y_meas {Ω : Type} [MeasurableSpace Ω] {a θ r : ℝ} {f : ℝ → ℝ} {c : ℕ → Ω → ℝ}
    (hf : Measurable f) (hc : ∀ i, Measurable (c i)) (n : ℕ) : Measurable (Y a θ r f c n) := by
  have hs (j : Fin 3) := (adjusted_measurable (a := a) (r := r) hf).comp (order_measurable hc n j)
  exact (combined_measurable θ).comp ((hs 0).prodMk (hs 1))

theorem ratio_nonneg {a b t : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hmono : MonotoneOn (densityRatio a f) (Icc a b)) (ht : t ∈ Icc a b) :
    0 ≤ densityRatio a f t := by
  rw [← densityRatio_at_left a f]
  exact hmono ⟨le_rfl, hab⟩ ht ht.1

theorem r_large {a b r : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hmono : MonotoneOn (densityRatio a f) (Icc a b))
    (hr : b + densityRatio a f b < r) : b < r :=
  (le_add_of_nonneg_right (ratio_nonneg hab hmono ⟨hab, le_rfl⟩)).trans_lt hr

theorem adjusted_mem {a b r t : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hmono : MonotoneOn (densityRatio a f) (Icc a b))
    (hr : b + densityRatio a f b < r) (ht : t ∈ Icc a b) :
    adjusted a r f t ∈ Icc 0 1 := by
  have hrs := ha.trans_le hab |>.trans (r_large hab hmono hr)
  have hq := ratio_nonneg hab hmono ht
  have hq' := hmono ht ⟨hab, le_rfl⟩ ht.2
  have htr : t + densityRatio a f t ≤ b + densityRatio a f b := add_le_add ht.2 hq'
  have hsum := (div_lt_one hrs).2 (htr.trans_lt hr)
  unfold adjusted
  rw [add_div] at hsum
  exact ⟨by linarith, by linarith [div_nonneg (ha.le.trans ht.1) hrs.le, div_nonneg hq hrs.le]⟩

theorem X_bound {Ω : Type} {a b r : ℝ} {c : ℕ → Ω → ℝ} {ω : Ω}
    (ha : 0 < a) (hab : a ≤ b) (hr : b < r) (hsupp : ∀ i, c i ω ∈ Icc a b)
    (n : ℕ) : ‖X r c n ω‖ ≤ 1 := by
  have hrs := (ha.trans_le hab).trans hr
  have h := order_mem hsupp n 2
  have hlo : 0 ≤ 1 - orderStat c n 2 ω / r := by
    have := (div_lt_one hrs).2 (h.2.trans_lt hr)
    linarith
  have hhi : 1 - orderStat c n 2 ω / r ≤ 1 :=
    sub_le_self _ (div_nonneg (ha.le.trans h.1) hrs.le)
  rw [X, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ hlo hhi

theorem Y_bound {Ω : Type} {a b θ r : ℝ} {f : ℝ → ℝ} {c : ℕ → Ω → ℝ} {ω : Ω}
    (ha : 0 < a) (hab : a ≤ b) (hθ : 0 < θ) (hθ' : θ < 1)
    (hmono : MonotoneOn (densityRatio a f) (Icc a b))
    (hr : b + densityRatio a f b < r) (hsupp : ∀ i, c i ω ∈ Icc a b)
    (n : ℕ) : ‖Y a θ r f c n ω‖ ≤ 1 + 1 / (2 * (1 - θ)) := by
  let s₀ := adjusted a r f (orderStat c n 0 ω)
  let s₁ := adjusted a r f (orderStat c n 1 ω)
  have h0 := adjusted_mem ha hab hmono hr (order_mem hsupp n 0)
  have h1 := adjusted_mem ha hab hmono hr (order_mem hsupp n 1)
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := h0
  have hs₁ : s₁ ∈ Icc (0 : ℝ) 1 := h1
  have hdiff : 0 ≤ max 0 (s₁ - θ * s₀) := le_max_left _ _
  have hdiff' : max 0 (s₁ - θ * s₀) ≤ 1 :=
    max_le zero_le_one ((sub_le_self _ (mul_nonneg hθ.le hs₀.1)).trans hs₁.2)
  have hθpos : 0 < 1 - θ := sub_pos.mpr hθ'
  have hcoeff : 0 ≤ 1 + θ := by linarith
  have hsum : 0 ≤ combined θ s₀ s₁ := by
    unfold combined
    positivity
  change ‖combined θ s₀ s₁‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg hsum]
  apply add_le_add
  · have hsq : s₀ ^ 2 ≤ 1 := pow_le_one₀ hs₀.1 hs₀.2
    have hmul := mul_le_mul_of_nonneg_left hsq hcoeff
    linarith
  · exact div_le_div_of_nonneg_right (pow_le_one₀ hdiff hdiff') (by positivity)

theorem combined_self {θ m : ℝ} (hθ : θ < 1) (hm : 0 ≤ m) :
    combined θ m m = m ^ 2 := by
  have hθpos : 0 < 1 - θ := sub_pos.mpr hθ
  have h : 0 ≤ m - θ * m := by
    rw [← one_sub_mul]
    exact mul_nonneg hθpos.le hm
  rw [combined, max_eq_right h]
  field_simp [hθpos.ne']
  ring

theorem pointwise_limits {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b θ r : ℝ} {f : ℝ → ℝ} {c : ℕ → Ω → ℝ}
    (ha : 0 < a) (hab : a < b) (hθ : θ < 1) (hr : b < r)
    (hf : IntegrableOn f (Icc a b)) (hpos : ∀ x ∈ Ioc a b, 0 < f x)
    (hmono : MonotoneOn (densityRatio a f) (Icc a b))
    (hc : ∀ i, Measurable (c i)) (hInd : iIndepFun c μ)
    (hlaw : ∀ i, Measure.map (c i) μ =
      (volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (f x))) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => X r c n ω) atTop (𝓝 ((1 - a / r) ^ 2)) ∧
      Tendsto (fun n => Y a θ r f c n ω) atTop (𝓝 ((1 - a / r) ^ 2)) := by
  filter_upwards [samples_mem hc hlaw, order_tendsto hab hc hInd hlaw hf hpos] with ω hsupp hlim
  have hS (j : Fin 3) :
      Tendsto (fun n => adjusted a r f (orderStat c n j ω)) atTop (𝓝 (1 - a / r)) := by
    have hq := ratio_order_limit hab hf hpos hmono (fun n => order_mem hsupp n j) (hlim j)
    simpa only [adjusted, zero_div, sub_zero] using
      ((tendsto_const_nhds.sub ((hlim j).div_const r)).sub (hq.div_const r))
  constructor
  · exact (tendsto_const_nhds.sub ((hlim 2).div_const r)).pow 2
  · have hy := (combined_continuous θ).continuousAt.tendsto.comp ((hS 0).prodMk_nhds (hS 1))
    have hr0 := (ha.trans hab).trans hr
    have hm : 0 ≤ 1 - a / r := sub_nonneg.mpr ((div_lt_one hr0).2 (hab.trans hr)).le
    change Tendsto (fun n => combined θ (adjusted a r f (orderStat c n 0 ω))
      (adjusted a r f (orderStat c n 1 ω))) atTop (𝓝 ((1 - a / r) ^ 2))
    simpa only [Function.comp_def, combined_self hθ hm] using hy

end OMA.X_mo_184217

open OMA.X_mo_184217 in
theorem OMA.solution : type_of% @OMA.S_mo_184217.main := by
  intro Ω _ μ _ a b θ r f c ha hab hθ hθ' hf hfint hpos hmono hr hc hInd hlaw
  let limit : ℝ := (1 - a / r) ^ 2
  have hbr := r_large hab.le hmono hr
  have hr₀ := (ha.trans hab).trans hbr
  have hlimit : 0 < limit := by
    unfold limit
    exact sq_pos_of_pos (sub_pos.mpr ((div_lt_one hr₀).2 (hab.trans hbr)))
  have hω := pointwise_limits ha hab hθ' hbr hfint hpos hmono hc hInd hlaw
  have hsupp := samples_mem hc hlaw
  have hxBound (n : ℕ) : ∀ᵐ ω ∂μ, ‖X r c n ω‖ ≤ 1 :=
    hsupp.mono (fun _ h => X_bound ha hab.le hbr h n)
  have hyBound (n : ℕ) : ∀ᵐ ω ∂μ, ‖Y a θ r f c n ω‖ ≤ 1 + 1 / (2 * (1 - θ)) :=
    hsupp.mono (fun _ h => Y_bound ha hab.le hθ hθ' hmono hr h n)
  have hxLim : Tendsto (fun n : ℕ => ∫ ω, X r c n ω ∂μ) atTop (𝓝 limit) := by
    simpa using (tendsto_integral_filter_of_norm_le_const (μ := μ) (f := fun _ => limit)
      (.of_forall fun n => (X_meas hc n).aestronglyMeasurable)
      ⟨1, .of_forall hxBound⟩ (hω.mono fun _ h => h.1))
  have hyLim : Tendsto (fun n : ℕ => ∫ ω, Y a θ r f c n ω ∂μ) atTop (𝓝 limit) := by
    simpa using (tendsto_integral_filter_of_norm_le_const (μ := μ) (f := fun _ => limit)
      (.of_forall fun n => (Y_meas hf hc n).aestronglyMeasurable)
      ⟨_, .of_forall hyBound⟩ (hω.mono fun _ h => h.2))
  constructor
  · have hintX (n : ℕ) : Integrable (X r c n) μ :=
      (integrable_const (1 : ℝ)).mono' (X_meas hc n).aestronglyMeasurable (hxBound n)
    have hintY (n : ℕ) : Integrable (Y a θ r f c n) μ :=
      (integrable_const _).mono' (Y_meas hf hc n).aestronglyMeasurable (hyBound n)
    have heq (n : ℕ) :
        (∫ ω, (Y a θ r f c n ω - X r c n ω) ∂μ) =
          (∫ ω, Y a θ r f c n ω ∂μ) - (∫ ω, X r c n ω ∂μ) :=
      integral_sub (hintY n) (hintX n)
    simp_rw [heq]
    simpa using hyLim.sub hxLim
  · have hdiv := hyLim.div hxLim hlimit.ne'
    rw [div_self hlimit.ne'] at hdiv
    exact hdiv.congr (fun _ => rfl)
