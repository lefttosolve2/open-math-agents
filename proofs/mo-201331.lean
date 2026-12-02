import OMAStatements.S_mo_201331

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace OMA.P_mo_201331
open OMA.S_mo_201331

abbrev H := (Fin 1 → ℝ) × ℝ

noncomputable def η : ContDiffBump (0 : H) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def ψ (k : ℝ) : H → ℝ := fun p => η (k⁻¹ • p)

noncomputable def φ (n : ℕ) : H → ℝ := if Even n then ψ ((n : ℝ) + 1) else 0

noncomputable def G (q : H) : ℝ := ∑ j, (fderiv ℝ η q (dir 1 j)) ^ 2

lemma upper_meas : MeasurableSet (upper 1) := measurableSet_lt measurable_const measurable_snd

lemma ψ_smooth (k : ℝ) : ContDiff ℝ ∞ (ψ k) :=
  η.contDiff.comp (contDiff_id.const_smul _)

lemma φ_smooth (n : ℕ) : ContDiff ℝ ∞ (φ n) := by
  unfold φ; split_ifs
  · exact ψ_smooth _
  · exact contDiff_const

lemma φ_supp (n : ℕ) : HasCompactSupport (φ n) := by
  unfold φ; split_ifs
  · exact η.hasCompactSupport.comp_smul (inv_ne_zero (by positivity))
  · exact HasCompactSupport.zero

lemma fderiv_ψ (k : ℝ) (p v : H) : fderiv ℝ (ψ k) p v = k⁻¹ * fderiv ℝ η (k⁻¹ • p) v := by
  have h1 : HasFDerivAt (fun p : H => k⁻¹ • p) (k⁻¹ • ContinuousLinearMap.id ℝ H) p :=
    (hasFDerivAt_id p).const_smul k⁻¹
  have h2 := ((η.contDiff (n := 1)).differentiable (by norm_num) (k⁻¹ • p)).hasFDerivAt.comp p h1
  rw [show ψ k = ⇑η ∘ HSMul.hSMul k⁻¹ from rfl, h2.fderiv]
  simp [map_smul]

lemma sq_meas (f : H → ℝ) :
    Measurable fun p : H => ENNReal.ofReal (p.2 ^ (1 - (3 / 2 : ℝ)) *
      ∑ j, (fderiv ℝ f p (dir 1 j)) ^ 2) :=
  ((measurable_snd.pow_const _).mul (Finset.measurable_sum _ fun j _ =>
    (measurable_fderiv_apply_const ℝ f _).pow_const 2)).ennreal_ofReal

lemma normSq_sub (f g : H → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    normSq 1 (3 / 2) (f - g) ≤ 2 * normSq 1 (3 / 2) f + 2 * normSq 1 (3 / 2) g := by
  unfold normSq
  rw [← lintegral_const_mul _ (sq_meas f), ← lintegral_const_mul _ (sq_meas g),
    ← lintegral_add_left ((sq_meas f).const_mul _)]
  refine setLIntegral_mono' upper_meas fun p hp => ?_
  have hw : 0 ≤ p.2 ^ (1 - (3 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hp) _
  have key : p.2 ^ (1 - (3 / 2 : ℝ)) * ∑ j, (fderiv ℝ (f - g) p (dir 1 j)) ^ 2 ≤
      2 * (p.2 ^ (1 - (3 / 2 : ℝ)) * ∑ j, (fderiv ℝ f p (dir 1 j)) ^ 2) +
      2 * (p.2 ^ (1 - (3 / 2 : ℝ)) * ∑ j, (fderiv ℝ g p (dir 1 j)) ^ 2) := by
    rw [fderiv_sub (hf p) (hg p)]
    have hs : ∑ j, ((fderiv ℝ f p - fderiv ℝ g p) (dir 1 j)) ^ 2 ≤
        2 * ∑ j, (fderiv ℝ f p (dir 1 j)) ^ 2 + 2 * ∑ j, (fderiv ℝ g p (dir 1 j)) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [ContinuousLinearMap.sub_apply]
      nlinarith [sq_nonneg (fderiv ℝ f p (dir 1 j) + fderiv ℝ g p (dir 1 j))]
    nlinarith [mul_le_mul_of_nonneg_left hs hw]
  refine (ENNReal.ofReal_le_ofReal key).trans ?_
  refine (ENNReal.ofReal_add_le).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_mul (p := 2) (by norm_num),
    ENNReal.ofReal_ofNat]

lemma G_cont : Continuous G :=
  continuous_finsetSum _ fun _ _ =>
    (((η.contDiff (n := 1)).continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2

lemma G_zero (q : H) (hq : 2 < ‖q‖) : G q = 0 := by
  have : fderiv ℝ η q = 0 := by
    by_contra h
    have := support_fderiv_subset ℝ (f := (η : H → ℝ)) h
    rw [η.tsupport_eq] at this
    simp [η, Metric.mem_closedBall, dist_zero_right] at this; linarith
  simp [G, this]

/-- The constant `C = ∫_{y>0} y^{-1/2} |∇η|²` is finite. -/
lemma C_fin : ∫⁻ q in upper 1, ENNReal.ofReal (q.2 ^ (1 - (3 / 2 : ℝ)) * G q) ≠ ⊤ := by
  obtain ⟨M, hM⟩ := G_cont.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall (0 : H) 2) fun q hq =>
      G_zero q (by simpa [Metric.mem_closedBall] using hq))
  have hI : IntegrableOn (fun y : ℝ => M * y ^ (1 - (3 / 2 : ℝ))) (Ioc 0 2) :=
    (intervalIntegral.intervalIntegrable_rpow' (r := 1 - (3 / 2 : ℝ)) (by norm_num) (a := 0) (b := 2)).1.const_mul M
  have hb : ∫⁻ q in upper 1, ENNReal.ofReal (q.2 ^ (1 - (3 / 2 : ℝ)) * G q) ≤
      ∫⁻ q : H, (Metric.closedBall (0 : Fin 1 → ℝ) 2).indicator 1 q.1 *
        (Ioc (0:ℝ) 2).indicator (fun y => ENNReal.ofReal (M * y ^ (1 - (3 / 2 : ℝ)))) q.2 := by
    rw [← lintegral_indicator upper_meas]
    refine lintegral_mono fun q => ?_
    by_cases hu : q ∈ upper 1
    · rw [indicator_of_mem hu]
      by_cases hq : ‖q‖ ≤ 2
      · have h1 : q.1 ∈ Metric.closedBall (0 : Fin 1 → ℝ) 2 := by
          simpa using (norm_fst_le q).trans hq
        have h2 : q.2 ∈ Ioc (0:ℝ) 2 := ⟨hu, (le_abs_self _).trans ((norm_snd_le q).trans hq)⟩
        rw [indicator_of_mem h1, indicator_of_mem h2, Pi.one_apply, one_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        have hw : 0 ≤ q.2 ^ (1 - (3 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hu) _
        have := hM q; rw [Real.norm_eq_abs] at this
        nlinarith [le_abs_self (G q)]
      · simp [G_zero q (by linarith)]
    · simp [indicator_of_notMem hu]
  refine ne_top_of_le_ne_top ?_ hb
  rw [Measure.volume_eq_prod, lintegral_prod_mul (by measurability) (by measurability),
    lintegral_indicator measurableSet_closedBall, lintegral_indicator measurableSet_Ioc]
  refine ENNReal.mul_ne_top ?_ (hI.lintegral_lt_top).ne
  have := (isCompact_closedBall (0 : Fin 1 → ℝ) 2).measure_lt_top (μ := volume)
  simpa using this.ne

lemma normSq_ψ (k : ℝ) (hk : 0 < k) : normSq 1 (3 / 2) (ψ k) =
    ENNReal.ofReal (k ^ (1 - (3 / 2 : ℝ))) *
      ∫⁻ q in upper 1, ENNReal.ofReal (q.2 ^ (1 - (3 / 2 : ℝ)) * G q) := by
  set F : H → ENNReal := (upper 1).indicator fun q => ENNReal.ofReal
    (k ^ (1 - (3 / 2 : ℝ)) * k⁻¹ ^ 2) * ENNReal.ofReal (q.2 ^ (1 - (3 / 2 : ℝ)) * G q)
  have hpt : ∀ p : H, (upper 1).indicator (fun p => ENNReal.ofReal (p.2 ^ (1 - (3 / 2 : ℝ)) *
      ∑ j, (fderiv ℝ (ψ k) p (dir 1 j)) ^ 2)) p = F (k⁻¹ • p) := by
    intro p
    have hmem : k⁻¹ • p ∈ upper 1 ↔ p ∈ upper 1 := by
      simp only [OMA.S_mo_201331.upper, mem_setOf_eq, Prod.smul_snd, smul_eq_mul]
      constructor <;> intro h <;> [nlinarith [mul_inv_cancel₀ hk.ne']; positivity]
    simp only [F]
    by_cases hp : p ∈ upper 1
    · rw [indicator_of_mem hp, indicator_of_mem (hmem.2 hp), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hp' : (0:ℝ) < p.2 := hp
      have e : p.2 = k * (k⁻¹ • p).2 := by simp [smul_eq_mul]; field_simp
      simp only [fderiv_ψ, G, mul_pow, ← Finset.mul_sum]
      rw [e, Real.mul_rpow hk.le (by simp; positivity)]
      simp only [Prod.smul_snd, smul_eq_mul]; ring
    · rw [indicator_of_notMem hp, indicator_of_notMem (fun h => hp (hmem.1 h))]
  unfold normSq
  rw [← lintegral_indicator upper_meas, lintegral_congr hpt]
  haveI : (volume : Measure H).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have hmap := Measure.map_addHaar_smul (volume : Measure H) (inv_ne_zero hk.ne')
  let e := (Homeomorph.smul (α := H) (isUnit_iff_ne_zero.2 (inv_ne_zero hk.ne')).unit).toMeasurableEquiv
  rw [show (∫⁻ a : H, F (k⁻¹ • a)) = ∫⁻ a, F (e a) from rfl, ← lintegral_map_equiv F e]
  change ∫⁻ q, F q ∂(Measure.map (fun p : H => k⁻¹ • p) volume) = _
  rw [hmap, lintegral_smul_measure, lintegral_indicator upper_meas, lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 2
  simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
  rw [abs_of_pos (by positivity)]; field_simp
  norm_num [div_pow] <;> field_simp

lemma normSq_φ_le (n : ℕ) : normSq 1 (3 / 2) (φ n) ≤ ENNReal.ofReal (((n : ℝ) + 1) ^
    (1 - (3 / 2 : ℝ))) * ∫⁻ q in upper 1, ENNReal.ofReal (q.2 ^ (1 - (3 / 2 : ℝ)) * G q) := by
  unfold φ; split_ifs
  · exact (normSq_ψ _ (by positivity)).le
  · simp [normSq]

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_201331.main) := by
  intro h
  have hdiff : ∀ n, Differentiable ℝ (φ n) := fun n => (φ_smooth n).differentiable (by simp)
  have hw : Tendsto (fun n : ℕ => 2 * normSq 1 (3 / 2) (φ n)) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 1) ^ (1 - (3 / 2 : ℝ))))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      rw [show (1 - (3 / 2 : ℝ)) = -(1 / 2) by norm_num]
      exact (tendsto_rpow_neg_atTop (by norm_num)).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hr (Or.inr C_fin))
      (a := 2) (Or.inr ENNReal.ofNat_ne_top)
    simp only [zero_mul, mul_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le)
      fun n => by gcongr; exact normSq_φ_le n
  have hC : ∀ ε : ENNReal, 0 < ε → ∃ M, ∀ n ≥ M, ∀ m ≥ M,
      normSq 1 (3 / 2) (φ n - φ m) < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 hw).2 (ε / 2) (ENNReal.half_pos hε.ne'))
    refine ⟨M, fun n hn m hm => (normSq_sub _ _ (hdiff n) (hdiff m)).trans_lt ?_⟩
    calc _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hM n hn) (hM m hm)
      _ = ε := ENNReal.add_halves ε
  obtain ⟨ϕ, hae, -⟩ := h 1 (3 / 2) (by norm_num) (by norm_num) φ
    (fun n => ⟨φ_smooth n, φ_supp n⟩) hC
  have hne : volume.restrict (upper 1) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact ((isOpen_lt continuous_const continuous_snd).measure_pos _ ⟨(0, 1), by
      simp [OMA.S_mo_201331.upper]⟩).ne'
  have := ae_neBot.2 hne
  obtain ⟨p, hp⟩ := hae.exists
  have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  have h2' : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id
  have hev : Tendsto (fun n : ℕ => φ (2 * n) p) atTop (𝓝 1) := by
    have hk : Tendsto (fun n : ℕ => (((2 * n : ℕ) : ℝ) + 1)⁻¹ • p) atTop (𝓝 0) := by
      rw [← zero_smul ℝ p]
      refine Tendsto.smul_const ?_ p
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.comp h2))
    have := (η.continuous.tendsto 0).comp hk
    rw [η.one_of_mem_closedBall (by simp [η])] at this
    refine this.congr fun n => ?_
    simp [φ, ψ]
  have hod : Tendsto (fun n : ℕ => φ (2 * n + 1) p) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun n => ?_
    simp [φ]
  have := tendsto_nhds_unique (hp.comp h2) hev
  have := tendsto_nhds_unique (hp.comp h2') hod
  linarith

end OMA.P_mo_201331

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201331.main) := OMA.P_mo_201331.disproof_aux
