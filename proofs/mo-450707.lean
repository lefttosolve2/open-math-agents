import OMAStatements.S_mo_450707

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology

namespace RegressionLimit
open OMA.S_mo_450707

private noncomputable def kernel (b t x : ℝ) : ℂ :=
  (b * x ^ (-(b + 1))) • (Complex.exp (I * ↑(t*x)) - 1)

private theorem bound (b t : ℝ) {x : ℝ} (hx : 0 < x) (hb : 0 < b) :
    ‖kernel b t x‖ ≤ (b * ‖t‖) * x ^ (-b) := by
  rw [kernel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (b * x ^ (-(b + 1))) * ‖t*x‖ := by
      gcongr
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by
      rw [norm_mul, Real.norm_eq_abs x, abs_of_pos hx]
      have h : x ^ (-(b+1)) * x = x ^ (-b) := by
        nth_rw 2 [← Real.rpow_one x]
        rw [← Real.rpow_add hx]
        ring_nf
      linear_combination b * ‖t‖ * h

private theorem bound_far (b t : ℝ) {x : ℝ} (hx : 0 < x) (hb : 0 < b) :
    ‖kernel b t x‖ ≤ (2*b) * x ^ (-(b+1)) := by
  rw [kernel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := norm_sub_le (Complex.exp (I * ↑(t*x))) 1
  simp [Complex.norm_exp] at h
  calc
    _ ≤ (b * x ^ (-(b+1))) * 2 := by
      gcongr
      norm_num [Complex.ofReal_mul] at h ⊢
      exact h
    _ = _ := by ring

private theorem kernel_int (b t : ℝ) (hb : 0 < b) (hb' : b < 1) :
    IntegrableOn (kernel b t) (Ioi 0) := by
  have hnear : IntegrableOn (kernel b t) (Ioo 0 1) := by
    apply ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := -b) zero_lt_one).2
      (by linarith)).const_mul (b * ‖t‖) |>.mono' (by unfold kernel; fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    exact bound b t hx.1 hb
  have hfar : IntegrableOn (kernel b t) (Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply (integrableOn_Ioi_rpow_of_lt (by linarith : -(b+1) < -1) zero_lt_one).const_mul
      (2*b) |>.mono' (by unfold kernel; fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact bound_far b t (lt_trans zero_lt_one hx) hb
  apply (hnear.union hfar).mono_set
  intro x hx
  by_cases h : x < 1
  · exact Or.inl ⟨hx,h⟩
  · exact Or.inr (le_of_not_gt h)

private theorem pareto_increment (b t : ℝ) (hb : 0 < b) :
    charFun (paretoMeasure 1 b) t - 1 = ∫ x in Ioi 1, kernel b t x := by
  let P := paretoMeasure 1 b
  let : IsProbabilityMeasure P := isProbabilityMeasure_paretoMeasure zero_lt_one hb
  let f (x : ℝ) := Complex.exp (I * ↑(t*x))
  have hf : Integrable f P := Integrable.of_bound (by unfold f; fun_prop) 1
    (ae_of_all _ fun x ↦ by simp [f, Complex.norm_exp])
  change charFun P t - 1 = _
  rw [charFun_apply_real]
  have he (x : ℝ) : Complex.exp (↑t * ↑x * I) = f x := by simp [f, mul_comm I]
  simp_rw [he]
  rw [show (1 : ℂ) = ∫ _ : ℝ, (1 : ℂ) ∂P by simp, ← integral_sub hf (integrable_const _)]
  change (∫ x, f x - 1 ∂volume.withDensity (paretoPDF 1 b)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (f := paretoPDF 1 b) (by unfold paretoPDF; fun_prop)
      (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)]
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : 1 ≤ x
  · rw [paretoPDF_of_le hx, ENNReal.toReal_ofReal (by positivity), Set.indicator_of_mem (show x ∈ Ici (1:ℝ) from hx)]
    simp [kernel, f]
  · simp [paretoPDF_of_lt (lt_of_not_ge hx), hx]

private theorem kernel_scale (b t a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    kernel b (a*t) x = (a ^ b * a) • kernel b t (a*x) := by
  unfold kernel
  rw [Real.mul_rpow ha.le hx.le, smul_smul]
  congr 1
  · have h : a ^ b * a * a ^ (-(b+1)) = 1 := by
      calc
        _ = (a ^ b * a ^ (1:ℝ)) * a ^ (-(b+1)) := by rw [Real.rpow_one]
        _ = 1 := by rw [← Real.rpow_add ha, ← Real.rpow_add ha]; simp
    linear_combination -b * x ^ (-(b+1)) * h
  · rw [mul_assoc, mul_left_comm t a x]

private theorem increment_scaled (b t a : ℝ) (hb : 0 < b) (ha : 0 < a) :
    charFun (paretoMeasure 1 b) (a*t) - 1 = a ^ b • ∫ x in Ioi a, kernel b t x := by
  rw [pareto_increment b _ hb]
  calc
    _ = ∫ x in Ioi 1, (a ^ b * a) • kernel b t (a*x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      exact fun x hx ↦ kernel_scale b t a x ha (lt_trans zero_lt_one hx)
    _ = _ := by
      rw [integral_smul, integral_comp_mul_left_Ioi _ _ ha, smul_smul, mul_one]
      congr 1
      field_simp

private theorem exponent_scale (b t a : ℝ) (ha : 0 < a) :
    exponent b (a*t) = a ^ b • exponent b t := by
  change (∫ x in Ioi 0, kernel b (a*t) x) = _
  calc
    _ = ∫ x in Ioi 0, (a ^ b * a) • kernel b t (a*x) :=
      setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ kernel_scale b t a x ha hx)
    _ = _ := by
      rw [integral_smul, integral_comp_mul_left_Ioi _ _ ha, smul_smul, mul_zero]
      change _ • _ = _ • ∫ x in Ioi 0, kernel b t x
      congr 1
      field_simp

private theorem exponent_cont (b : ℝ) (hb : 0 < b) : ContinuousAt (exponent b) 0 := by
  have he0 : exponent b 0 = 0 := by simp [exponent]
  rw [ContinuousAt, he0, tendsto_zero_iff_norm_tendsto_zero]
  let M := ‖exponent b 1‖ + ‖exponent b (-1)‖
  have hc : Tendsto (fun t : ℝ ↦ |t| ^ b * M) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ ↦ |t| ^ b * M) :=
      ((Real.continuous_rpow_const hb.le).comp continuous_abs).mul continuous_const
    simpa [Real.zero_rpow hb.ne'] using h.tendsto 0
  apply squeeze_zero (fun _ ↦ norm_nonneg _) _ hc
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h := exponent_scale b (-1) (-t) (neg_pos.mpr ht)
    simp only [mul_neg, mul_one, neg_neg] at h
    rw [h, norm_smul, abs_of_neg ht, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
      (Real.rpow_nonneg (by linarith) _)
  · simp [he0, Real.zero_rpow hb.ne']
  · have h := exponent_scale b 1 t ht
    rw [mul_one] at h
    rw [h, norm_smul, abs_of_pos ht, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
      (Real.rpow_nonneg ht.le _)

private noncomputable def scale (b : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-(1/b))

private theorem scale_zero (b : ℝ) (hb : 0 < b) :
    Tendsto (scale b) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (one_div_pos.mpr hb)).comp tendsto_natCast_atTop_atTop

private theorem cutoff (b t : ℝ) (hb : 0 < b) (hb' : b < 1) :
    Tendsto (fun n ↦ ∫ x in Ioi (scale b n), kernel b t x) atTop (𝓝 (exponent b t)) := by
  let s (n : ℕ) := Ioi (scale b (n+1))
  have hu : ⋃ n, s n = Ioi 0 := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact lt_of_le_of_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _) hn
    · intro hx
      obtain ⟨n,hn⟩ := (((scale_zero b hb).comp (tendsto_add_atTop_nat 1)).eventually_lt_const hx).exists
      exact ⟨n,hn⟩
  have hm : Monotone s := by
    intro n m h
    apply Ioi_subset_Ioi
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
      (by simp [one_div, hb.le])
  have hh := tendsto_setIntegral_of_monotone (s := s) (fun _ ↦ measurableSet_Ioi) hm
    (hu ▸ kernel_int b t hb hb')
  rw [hu] at hh
  exact (tendsto_add_atTop_iff_nat 1).mp hh

private theorem pareto_powers (b t : ℝ) (hb : 0 < b) (hb' : b < 1) :
    Tendsto (fun n : ℕ ↦ (charFun (paretoMeasure 1 b) (scale b n*t)) ^ n) atTop
      (𝓝 (Complex.exp (exponent b t))) := by
  have hh := cutoff b t hb hb'
  have hl : Tendsto (fun n : ℕ ↦ (n:ℂ) * (charFun (paretoMeasure 1 b) (scale b n*t)-1))
      atTop (𝓝 (exponent b t)) := by
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have ha : 0 < scale b n := Real.rpow_pos_of_pos hn' _
    rw [increment_scaled b t _ hb ha]
    have hs : (scale b n)^b = (n:ℝ)⁻¹ := by
      rw [scale, ← Real.rpow_mul hn'.le, show -(1/b)*b = -1 by field_simp,
          Real.rpow_neg_one]
    rw [hs, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  simpa only [add_sub_cancel] using Complex.tendsto_one_add_pow_exp_of_tendsto hl

private theorem square_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (b : ℝ) (hb : 0 < b) (hb' : b < 1)
    (hi : iIndepFun Y P) (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hy : P.map (Y 0) = paretoMeasure 1 b) :
    ∃ ν : ProbabilityMeasure ℝ, (∀ t, charFun ν t = Complex.exp (exponent b t)) ∧
      TendstoInDistribution (fun n ω ↦ scale b n * ∑ i ∈ Finset.range n, Y i ω)
        atTop id (fun _ ↦ P) (ν : Measure ℝ) := by
  let S (n : ℕ) (ω : Ω) := scale b n * ∑ i ∈ Finset.range n, Y i ω
  have hm (n : ℕ) : AEMeasurable (S n) P :=
    (Finset.aemeasurable_fun_sum _ (fun i _ ↦ (hd i).aemeasurable_fst)).const_mul _
  let μ (n : ℕ) : ProbabilityMeasure ℝ := ⟨P.map (S n), Measure.isProbabilityMeasure_map (hm n)⟩
  have hcf (t : ℝ) : Tendsto (fun n ↦ charFun (μ n) t) atTop (𝓝 (Complex.exp (exponent b t))) := by
    apply (pareto_powers b t hb hb').congr
    intro n
    change _ = charFun (P.map (fun ω ↦ scale b n * ∑ i ∈ Finset.range n, Y i ω)) t
    rw [charFun_map_mul_comp, (hi.restrict _).charFun_map_fun_finsetSum_eq_prod
      (fun i _ ↦ (hd i).aemeasurable_fst)]
    · simp [fun i ↦ (hd i).map_eq, hy]
    · exact Finset.aemeasurable_fun_sum _ fun i _ ↦ (hd i).aemeasurable_fst
  have ht := isTightMeasureSet_of_tendsto_charFun
    (Complex.continuous_exp.continuousAt.comp (exponent_cont b hb)) hcf
  have hc : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa [Set.range, Set.image, Set.mem_setOf_eq] using ht)
  obtain ⟨ν, _, k, hk, hlim⟩ := hc.tendsto_subseq (fun i ↦ subset_closure (mem_range_self i))
  have hid (t : ℝ) : charFun (ν : Measure ℝ) t = Complex.exp (exponent b t) :=
    tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hlim t)
      ((hcf t).comp hk.tendsto_atTop)
  refine ⟨ν, hid, hm, measurable_id.aemeasurable, ?_⟩
  have hmap : (⟨(ν : Measure ℝ).map id, Measure.isProbabilityMeasure_map measurable_id.aemeasurable⟩ :
      ProbabilityMeasure ℝ) = ν := Subtype.ext Measure.map_id
  rw [hmap]
  exact ProbabilityMeasure.tendsto_of_tendsto_charFun
    (μ := μ) (μ₀ := ν) (fun t ↦ (hid t).symm ▸ hcf t)

theorem result : type_of% @OMA.S_mo_450707.main := by
  intro Ω _ P _ X ε b hb hb' hi hd hSq hInt
  let Y (i : ℕ) (ω : Ω) := X i ω ^ 2
  let W (i : ℕ) (ω : Ω) := X i ω * ε i ω
  have hY : iIndepFun Y P := hi.comp (fun _ (p : ℝ × ℝ) ↦ p.1 ^ 2) (by fun_prop)
  have hW : iIndepFun W P := hi.comp (fun _ (p : ℝ × ℝ) ↦ p.1 * p.2) (by fun_prop)
  have dY (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    (hd i).comp (u := fun p : ℝ × ℝ ↦ p.1 ^ 2) (by fun_prop)
  have dW (i : ℕ) : IdentDistrib (W i) (W 0) P P :=
    (hd i).comp (u := fun p : ℝ × ℝ ↦ p.1 * p.2) (by fun_prop)
  have hb0 : 0 < b := by linarith
  obtain ⟨ν, hν, hL⟩ := square_limit P Y b hb0 hb' hY dY hSq
  refine ⟨ν,hν,fun D ↦ ?_⟩
  let T (n : ℕ) (ω : Ω) := scale b n * ∑ i ∈ Finset.range n, W i ω
  have hm (n : ℕ) : AEMeasurable (T n) P :=
    (Finset.aemeasurable_fun_sum _ (fun i _ ↦ (dW i).aemeasurable_fst)).const_mul _
  have hf : Tendsto (fun n : ℕ ↦ (n:ℝ) ^ (-(1/b - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by rw [sub_pos, lt_div_iff₀ hb0]; simpa using hb')).comp
      tendsto_natCast_atTop_atTop
  have hz : TendstoInMeasure P T atTop (fun _ ↦ 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun i ↦ (hm i).aestronglyMeasurable)
    filter_upwards [strong_law_ae_real W hInt (fun _ _ hij ↦ hW.indepFun hij) dW] with ω hω
    have h := hf.mul hω
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    change (n:ℝ) ^ (-(1/b-1)) * ((∑ i ∈ Finset.range n, W i ω) / n) = _
    have hpow : (n:ℝ) ^ (-(1/b-1)) = scale b n * n := by
      rw [show -(1/b-1) = -(1/b)+1 by ring, Real.rpow_add hn', Real.rpow_one, scale]
    rw [hpow]
    unfold T
    field_simp
  have hh := hL.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ ↦ D * p.1 + p.2) (by fun_prop) hz hm
  apply hh.congr
  · intro n
    filter_upwards with ω
    simp [T, Y, W, scale, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · filter_upwards with z
    simp

end RegressionLimit

theorem OMA.solution : type_of% @OMA.S_mo_450707.main := RegressionLimit.result

