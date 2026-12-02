import OMAStatements.S_mo_439821
import Mathlib

namespace OMA.S_mo_439821

open Filter Set Topology Metric Polynomial MeasureTheory

private lemma remove_zero_at {V : Set ℂ} (hV : IsOpen V) {w : ℂ} (hw : w ∈ V)
    {q : ℂ → ℂ} (hq : ContinuousAt q w) (hqw : q w ≠ 0) :
    ∀ (n : ℕ) (f : ℂ → ℂ), DifferentiableOn ℂ f V →
      (∀ᶠ z in 𝓝 w, f z = (z - w) ^ n * q z) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧ g w ≠ 0 ∧ ∀ z, f z = (z - w) ^ n * g z := by
  intro n
  induction n with
  | zero =>
    intro f hf hev
    refine ⟨f, hf, ?_, fun z => by simp⟩
    have hw_eq : f w = q w := by simpa using hev.self_of_nhds
    rwa [hw_eq]
  | succ n ih =>
    intro f hf hev
    have hfw : f w = 0 := by simpa using hev.self_of_nhds
    have hf1 : DifferentiableOn ℂ (dslope f w) V :=
      (Complex.differentiableOn_dslope (hV.mem_nhds hw)).2 hf
    have hne_ev : ∀ᶠ z in 𝓝[≠] w, dslope f w z = (z - w) ^ n * q z := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev, self_mem_nhdsWithin] with z hz hzw
      have hsub : z - w ≠ 0 := sub_ne_zero.2 hzw
      have h1 : (z - w) * dslope f w z = f z := by
        simpa [smul_eq_mul] using sub_smul_dslope_of_zero hfw z
      rw [hz, pow_succ'] at h1
      exact mul_left_cancel₀ hsub (by simpa [mul_assoc] using h1)
    have hcont1 : ContinuousAt (dslope f w) w :=
      (hf1.differentiableAt (hV.mem_nhds hw)).continuousAt
    have hcont2 : ContinuousAt (fun z => (z - w) ^ n * q z) w :=
      ((continuousAt_id.sub continuousAt_const).pow n).mul hq
    have hlim1 : Tendsto (dslope f w) (𝓝[≠] w) (𝓝 (dslope f w w)) :=
      hcont1.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun z => (z - w) ^ n * q z) (𝓝[≠] w) (𝓝 ((w - w) ^ n * q w)) :=
      hcont2.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2' : Tendsto (dslope f w) (𝓝[≠] w) (𝓝 ((w - w) ^ n * q w)) :=
      hlim2.congr' (hne_ev.mono fun _ h => h.symm)
    have hval_w : dslope f w w = (w - w) ^ n * q w :=
      tendsto_nhds_unique hlim1 hlim2'
    have hev1 : ∀ᶠ z in 𝓝 w, dslope f w z = (z - w) ^ n * q z := by
      rw [eventually_nhds_iff_ball]
      rw [eventually_nhdsWithin_iff] at hne_ev
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hne_ev
      refine ⟨ε, hε, fun z hz => ?_⟩
      by_cases hzw : z = w
      · subst hzw; exact hval_w
      · exact hball z hz hzw
    obtain ⟨g, hg, hgw, hfg⟩ := ih (dslope f w) hf1 hev1
    refine ⟨g, hg, hgw, fun z => ?_⟩
    have h1 : (z - w) * dslope f w z = f z := by
      simpa [smul_eq_mul] using sub_smul_dslope_of_zero hfw z
    rw [← h1, hfg z, pow_succ']
    ring

private lemma factor_zeros_finset {V : Set ℂ} (hV : IsOpen V) (hVpre : IsPreconnected V) :
    ∀ (S : Finset ℂ), (∀ w ∈ S, w ∈ V) →
      ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f V → (∃ z₀ ∈ V, f z₀ ≠ 0) →
      ∃ (P : Polynomial ℂ) (g : ℂ → ℂ),
        DifferentiableOn ℂ g V ∧
        (∀ w ∈ S, g w ≠ 0) ∧
        (∀ z, f z = P.eval z * g z) ∧
        (∀ z ∉ S, f z ≠ 0 → g z ≠ 0) := by
  intro S
  induction S using Finset.induction with
  | empty =>
    intro _ f hf _
    exact ⟨1, f, hf, by simp, fun z => by simp, fun _ _ h => h⟩
  | @insert w S hwS ih =>
    intro hSV f hf ⟨z₀, hz₀V, hfz₀⟩
    have hwV : w ∈ V := hSV w (Finset.mem_insert_self w S)
    have hfan : AnalyticOnNhd ℂ f V := hf.analyticOnNhd hV
    have hnot_ev : ¬ ∀ᶠ z in 𝓝 w, f z = 0 := by
      intro hev0
      have hzero : EqOn f 0 V :=
        hfan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hVpre hwV hev0
      exact hfz₀ (hzero hz₀V)
    obtain ⟨n, q, hqan, hqw, hev⟩ :=
      (hfan w hwV).exists_eventuallyEq_pow_smul_nonzero_iff.2 hnot_ev
    have hev' : ∀ᶠ z in 𝓝 w, f z = (z - w) ^ n * q z :=
      hev.mono fun z hz => by simpa [smul_eq_mul] using hz
    obtain ⟨g₁, hg₁, hg₁w, hfg₁⟩ := remove_zero_at hV hwV hqan.continuousAt hqw n f hf hev'
    have hg₁_nz : ∃ z₁ ∈ V, g₁ z₁ ≠ 0 := ⟨w, hwV, hg₁w⟩
    obtain ⟨P, g, hg, hgS, hg₁eq, hg_pres⟩ :=
      ih (fun u hu => hSV u (Finset.mem_insert_of_mem hu)) g₁ hg₁ hg₁_nz
    refine ⟨(X - C w) ^ n * P, g, hg, ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | huS
      · intro hgw0
        have := hg₁eq u
        rw [hgw0, mul_zero] at this
        exact hg₁w this
      · exact hgS u huS
    · intro z
      rw [hfg₁ z, hg₁eq z]
      simp [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_assoc]
    · intro z hz hfz
      have hzS : z ∉ S := fun h => hz (Finset.mem_insert_of_mem h)
      have hg₁z : g₁ z ≠ 0 := by
        intro h0
        have := hfg₁ z
        rw [h0, mul_zero] at this
        exact hfz this
      exact hg_pres z hzS hg₁z

private lemma poly_reverse_sobolev_unit (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P : Polynomial ℂ, P.natDegree ≤ d →
      (∫ t in (0 : ℝ)..1, ‖(Polynomial.derivative P).eval (t : ℂ)‖) ≤
        K * ∫ t in (0 : ℝ)..1, ‖P.eval (t : ℂ)‖ := by
  let mkP : (Fin (d + 1) → ℂ) → Polynomial ℂ := fun c => ∑ i : Fin (d + 1), C (c i) * X ^ (i : ℕ)
  let N0 : (Fin (d + 1) → ℂ) → ℝ := fun c => ∫ t in (0 : ℝ)..1, ‖(mkP c).eval (t : ℂ)‖
  let N1 : (Fin (d + 1) → ℂ) → ℝ := fun c => ∫ t in (0 : ℝ)..1, ‖(derivative (mkP c)).eval (t : ℂ)‖
  have hcont_eval : ∀ c : Fin (d + 1) → ℂ, Continuous (fun t : ℝ => ‖(mkP c).eval (t : ℂ)‖) := fun c =>
    continuous_norm.comp ((Polynomial.continuous_aeval (mkP c)).comp Complex.continuous_ofReal)
  have hcont_deriv : ∀ c : Fin (d + 1) → ℂ, Continuous (fun t : ℝ => ‖(derivative (mkP c)).eval (t : ℂ)‖) := fun c =>
    continuous_norm.comp ((Polynomial.continuous_aeval (derivative (mkP c))).comp Complex.continuous_ofReal)
  have hN0_nonneg : ∀ c : Fin (d + 1) → ℂ, 0 ≤ N0 c := fun c =>
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
  have hmkP_sub : ∀ c₁ c₂ : Fin (d + 1) → ℂ, mkP (c₁ - c₂) = mkP c₁ - mkP c₂ := fun c₁ c₂ => by
    simp only [mkP, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  have hmkP_smul : ∀ (r : ℝ) (c : Fin (d + 1) → ℂ), mkP (r • c) = C (r : ℂ) * mkP c := fun r c => by
    simp only [mkP, Pi.smul_apply, Complex.real_smul, map_mul, Finset.mul_sum, mul_assoc]
  have hN0_sub_le : ∀ c₁ c₂ : Fin (d + 1) → ℂ, N0 c₁ - N0 c₂ ≤ (d + 1 : ℝ) * ‖c₁ - c₂‖ := by
    intro c₁ c₂
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(mkP c₁).eval (t : ℂ)‖ - ‖(mkP c₂).eval (t : ℂ)‖ ≤ (d + 1 : ℝ) * ‖c₁ - c₂‖ := by
      intro t ht
      calc ‖(mkP c₁).eval (t : ℂ)‖ - ‖(mkP c₂).eval (t : ℂ)‖
          ≤ ‖(mkP c₁).eval (t : ℂ) - (mkP c₂).eval (t : ℂ)‖ := norm_sub_norm_le _ _
        _ = ‖(mkP (c₁ - c₂)).eval (t : ℂ)‖ := by rw [hmkP_sub, eval_sub]
        _ = ‖∑ i : Fin (d + 1), (c₁ i - c₂ i) * (t : ℂ) ^ (i : ℕ)‖ := by
            simp [mkP, eval_finsetSum]
        _ ≤ ∑ i : Fin (d + 1), ‖(c₁ i - c₂ i) * (t : ℂ) ^ (i : ℕ)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin (d + 1), ‖c₁ - c₂‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
            have htp : t ^ (i : ℕ) ≤ 1 := pow_le_one₀ ht.1 ht.2
            have hci : ‖c₁ i - c₂ i‖ ≤ ‖c₁ - c₂‖ := norm_le_pi_norm (c₁ - c₂) i
            calc ‖c₁ i - c₂ i‖ * t ^ (i : ℕ) ≤ ‖c₁ - c₂‖ * 1 :=
                  mul_le_mul hci htp (pow_nonneg ht.1 _) (norm_nonneg _)
              _ = ‖c₁ - c₂‖ := mul_one _
        _ = (d + 1 : ℝ) * ‖c₁ - c₂‖ := by simp [Nat.cast_add]
    unfold N0
    rw [← intervalIntegral.integral_sub ((hcont_eval c₁).intervalIntegrable _ _)
          ((hcont_eval c₂).intervalIntegrable _ _)]
    calc ∫ t in (0 : ℝ)..1, (‖(mkP c₁).eval (t : ℂ)‖ - ‖(mkP c₂).eval (t : ℂ)‖)
        ≤ ∫ _t in (0 : ℝ)..1, ((d + 1 : ℝ) * ‖c₁ - c₂‖) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (((hcont_eval c₁).sub (hcont_eval c₂)).intervalIntegrable _ _)
            intervalIntegrable_const h1
      _ = (d + 1 : ℝ) * ‖c₁ - c₂‖ := by simp
  have hN0_lip : ∀ c₁ c₂ : Fin (d + 1) → ℂ, |N0 c₁ - N0 c₂| ≤ (d + 1 : ℝ) * ‖c₁ - c₂‖ := fun c₁ c₂ =>
    abs_le.2 ⟨by have := hN0_sub_le c₂ c₁; rw [norm_sub_rev] at this; linarith, hN0_sub_le c₁ c₂⟩
  have hN0_cont : Continuous N0 :=
    (LipschitzWith.of_dist_le_mul (K := ⟨(d + 1 : ℝ), by positivity⟩) fun c₁ c₂ => by
      rw [Real.dist_eq, dist_eq_norm]
      exact hN0_lip c₁ c₂).continuous
  have hN1_bound : ∀ c : Fin (d + 1) → ℂ, N1 c ≤ ((d + 1 : ℝ) * d) * ‖c‖ := by
    intro c
    unfold N1
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(derivative (mkP c)).eval (t : ℂ)‖ ≤ ((d + 1 : ℝ) * d) * ‖c‖ := by
      intro t ht
      have hderiv_eq : (derivative (mkP c)).eval (t : ℂ) =
          ∑ i : Fin (d + 1), c i * ((i : ℕ) : ℂ) * (t : ℂ) ^ ((i : ℕ) - 1) := by
        simp only [mkP, map_sum, derivative_C_mul_X_pow, eval_finsetSum, eval_mul, eval_C,
          eval_pow, eval_X]
      rw [hderiv_eq]
      calc ‖∑ i : Fin (d + 1), c i * ((i : ℕ) : ℂ) * (t : ℂ) ^ ((i : ℕ) - 1)‖
          ≤ ∑ i : Fin (d + 1), ‖c i * ((i : ℕ) : ℂ) * (t : ℂ) ^ ((i : ℕ) - 1)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin (d + 1), (d : ℝ) * ‖c‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
                Real.norm_of_nonneg ht.1]
            have h1 : ‖c i‖ ≤ ‖c‖ := norm_le_pi_norm c i
            have h2 : ((i : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ i.2
            have h3 : t ^ ((i : ℕ) - 1) ≤ 1 := pow_le_one₀ ht.1 ht.2
            calc ‖c i‖ * ((i : ℕ) : ℝ) * t ^ ((i : ℕ) - 1)
                ≤ (‖c‖ * d) * 1 :=
                  mul_le_mul (mul_le_mul h1 h2 (by positivity) (norm_nonneg _))
                    h3 (pow_nonneg ht.1 _) (by positivity)
              _ = d * ‖c‖ := by ring
        _ = ((d + 1 : ℝ) * d) * ‖c‖ := by simp [Nat.cast_add]; ring
    calc ∫ t in (0 : ℝ)..1, ‖(derivative (mkP c)).eval (t : ℂ)‖
        ≤ ∫ _t in (0 : ℝ)..1, ((d + 1 : ℝ) * d) * ‖c‖ :=
          intervalIntegral.integral_mono_on (by norm_num)
            ((hcont_deriv c).intervalIntegrable _ _) intervalIntegrable_const hpt
      _ = ((d + 1 : ℝ) * d) * ‖c‖ := by simp
  have hN0_pos : ∀ c : Fin (d + 1) → ℂ, c ≠ 0 → 0 < N0 c := by
    intro c hc
    by_contra hle
    have hzero : N0 c = 0 := le_antisymm (not_lt.1 hle) (hN0_nonneg c)
    have hall : ∀ t ∈ Icc (0 : ℝ) 1, ‖(mkP c).eval (t : ℂ)‖ = 0 := by
      have h := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ => norm_nonneg _)
        ((hcont_eval c).intervalIntegrable 0 1)).1 hzero
      rw [Ioc_eq_empty (by norm_num : ¬ (1 : ℝ) < 0), union_empty] at h
      intro t ht
      by_contra hne
      have hpos : 0 < ‖(mkP c).eval (t : ℂ)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have hopen : IsOpen {s : ℝ | 0 < ‖(mkP c).eval (s : ℂ)‖} :=
        isOpen_lt continuous_const (hcont_eval c)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t hpos
      have hsub : Ioo (max 0 (t - ε)) (min 1 (t + ε)) ⊆
          {s : ℝ | s ∈ Ioc 0 1 ∧ ‖(mkP c).eval (s : ℂ)‖ ≠ 0} := by
        intro s ⟨hs1, hs2⟩
        have hs01 : s ∈ Ioc (0 : ℝ) 1 :=
          ⟨lt_of_le_of_lt (le_max_left _ _) hs1, (lt_of_lt_of_le hs2 (min_le_left _ _)).le⟩
        have hdist : dist s t < ε := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right (0 : ℝ) (t - ε)],
                 by linarith [min_le_right (1 : ℝ) (t + ε)]⟩
        exact ⟨hs01, (hball hdist).ne'⟩
      have hnonempty : max 0 (t - ε) < min 1 (t + ε) := by
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨by norm_num, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
      have hpos_vol : (0 : ENNReal) < volume (Ioo (max 0 (t - ε)) (min 1 (t + ε))) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.2 (sub_pos.2 hnonempty)
      have hzero_vol : volume {s : ℝ | s ∈ Ioc 0 1 ∧ ‖(mkP c).eval (s : ℂ)‖ ≠ 0} = 0 := by
        have h' : ∀ᵐ s ∂volume, s ∈ Ioc (0 : ℝ) 1 → ‖(mkP c).eval (s : ℂ)‖ = 0 :=
          (ae_restrict_iff' measurableSet_Ioc).1 h
        rw [ae_iff] at h'
        convert h' using 2
        ext s; simp [and_assoc]
      exact (ne_of_gt hpos_vol) (measure_mono_null hsub hzero_vol)
    have hPzero : mkP c = 0 := by
      by_contra hPne
      have hfin : ((mkP c).roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
      have hsub : Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ ((mkP c).roots.toFinset : Set ℂ) := by
        rintro _ ⟨t, ht, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hPne, IsRoot.def]
        exact norm_eq_zero.1 (hall t ht)
      have hinf : (Complex.ofReal '' Icc (0 : ℝ) 1).Infinite :=
        (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).image (Complex.ofReal_injective.injOn)
      exact hinf (hfin.subset hsub)
    apply hc
    ext i
    have hci := congrArg (fun P => P.coeff (i : ℕ)) hPzero
    simp only [mkP, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hci
    rw [Finset.sum_eq_single i] at hci
    · simpa using hci
    · intro j _ hji
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
      simp [hne]
    · intro hi; exfalso; exact hi (Finset.mem_univ i)
  have hS_compact : IsCompact (Metric.sphere (0 : Fin (d + 1) → ℂ) 1) := isCompact_sphere 0 1
  have hS_nonempty : (Metric.sphere (0 : Fin (d + 1) → ℂ) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    rw [mem_sphere_zero_iff_norm, Pi.norm_def]
    simp [Finset.sup_const]
  obtain ⟨c₀, hc₀S, hc₀min⟩ := hS_compact.exists_isMinOn hS_nonempty hN0_cont.continuousOn
  have hc₀ne : c₀ ≠ 0 := by
    intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hc₀S; norm_num at hc₀S
  have hm₀ : 0 < N0 c₀ := hN0_pos c₀ hc₀ne
  set K := ((d + 1 : ℝ) * d) / N0 c₀
  have hK_nonneg : 0 ≤ K := by positivity
  refine ⟨K, hK_nonneg, fun P hP => ?_⟩
  let c : Fin (d + 1) → ℂ := fun i => P.coeff (i : ℕ)
  have hPc : mkP c = P := by
    simp only [mkP, c]
    rw [Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i) (d + 1)]
    have hs := Polynomial.as_sum_range' P (d + 1) (Nat.lt_succ_of_le hP)
    simp_rw [← C_mul_X_pow_eq_monomial] at hs
    exact hs.symm
  rw [← hPc]
  change N1 c ≤ K * N0 c
  by_cases hc : c = 0
  · rw [hc]
    have h0 : mkP (0 : Fin (d + 1) → ℂ) = 0 := by simp [mkP]
    simp [N1, N0, h0]
  · have hcnorm : 0 < ‖c‖ := norm_pos_iff.2 hc
    let u : Fin (d + 1) → ℂ := (‖c‖⁻¹ : ℝ) • c
    have huS : u ∈ Metric.sphere (0 : Fin (d + 1) → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hcnorm.le),
          inv_mul_cancel₀ hcnorm.ne']
    have hN0_u : N0 c₀ ≤ N0 u := hc₀min huS
    have hN0_scale : N0 u = ‖c‖⁻¹ * N0 c := by
      unfold N0
      have hfun : ∀ t : ℝ, ‖(mkP u).eval (t : ℂ)‖ = ‖c‖⁻¹ * ‖(mkP c).eval (t : ℂ)‖ := fun t => by
        rw [hmkP_smul, eval_mul, eval_C, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.2 hcnorm.le)]
      simp_rw [hfun, intervalIntegral.integral_const_mul]
    have hN0_lb : N0 c₀ * ‖c‖ ≤ N0 c := by
      rw [hN0_scale] at hN0_u
      have := mul_le_mul_of_nonneg_right hN0_u hcnorm.le
      rwa [mul_comm (‖c‖⁻¹), mul_assoc, inv_mul_cancel₀ hcnorm.ne', mul_one] at this
    have hN1_ub := hN1_bound c
    calc N1 c ≤ ((d + 1 : ℝ) * d) * ‖c‖ := hN1_ub
      _ = K * (N0 c₀ * ‖c‖) := by simp only [K]; field_simp [hm₀.ne']
      _ ≤ K * N0 c := mul_le_mul_of_nonneg_left hN0_lb hK_nonneg

private lemma poly_reverse_sobolev_interval (P : Polynomial ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, a < b →
      (∫ x in a..b, ‖(Polynomial.derivative P).eval (x : ℂ)‖) ≤
        K / (b - a) * ∫ x in a..b, ‖P.eval (x : ℂ)‖ := by
  obtain ⟨K, hK, hbound⟩ := poly_reverse_sobolev_unit P.natDegree
  refine ⟨K, hK, fun a b hab => ?_⟩
  have hba : 0 < b - a := sub_pos.2 hab
  let Q : Polynomial ℂ := P.comp (C ((b - a : ℝ) : ℂ) * X + C (a : ℂ))
  have hQdeg : Q.natDegree ≤ P.natDegree := by
    refine le_trans natDegree_comp_le ?_
    have hlin : (C ((b - a : ℝ) : ℂ) * X + C (a : ℂ)).natDegree ≤ 1 := by
      refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
      exact le_trans (natDegree_C_mul_le _ _) (by simp)
    simpa using Nat.mul_le_mul_left P.natDegree hlin
  have hQ_eval : ∀ t : ℝ, Q.eval (t : ℂ) = P.eval (((b - a) * t + a : ℝ) : ℂ) := fun t => by
    simp [Q, eval_comp]
  have hQd_eval : ∀ t : ℝ, (derivative Q).eval (t : ℂ) =
      ((b - a : ℝ) : ℂ) * (derivative P).eval (((b - a) * t + a : ℝ) : ℂ) := fun t => by
    simp only [Q, derivative_comp, derivative_add, derivative_mul, derivative_C, derivative_X,
      zero_mul, zero_add, mul_one, add_zero, eval_mul, eval_comp, eval_add, eval_C, eval_X]
    push_cast; ring
  have hI0 : (b - a) * ∫ t in (0 : ℝ)..1, ‖Q.eval (t : ℂ)‖ =
      ∫ x in a..b, ‖P.eval (x : ℂ)‖ := by
    simp_rw [hQ_eval]
    have := intervalIntegral.integral_comp_mul_add (fun x : ℝ => ‖P.eval (x : ℂ)‖)
      (a := (0 : ℝ)) (b := 1) (c := b - a) (d := a) hba.ne'
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at this
    rw [this, ← mul_assoc, mul_inv_cancel₀ hba.ne', one_mul]
  have hI1 : ∫ t in (0 : ℝ)..1, ‖(derivative Q).eval (t : ℂ)‖ =
      ∫ x in a..b, ‖(derivative P).eval (x : ℂ)‖ := by
    have hfun : ∀ t : ℝ, ‖(derivative Q).eval (t : ℂ)‖ =
        (b - a) * ‖(derivative P).eval (((b - a) * t + a : ℝ) : ℂ)‖ := fun t => by
      rw [hQd_eval t, norm_mul, Complex.norm_real, Real.norm_of_nonneg hba.le]
    simp_rw [hfun, intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_comp_mul_add (fun x : ℝ => ‖(derivative P).eval (x : ℂ)‖)
      (a := (0 : ℝ)) (b := 1) (c := b - a) (d := a) hba.ne'
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at this
    rw [this, ← mul_assoc, mul_inv_cancel₀ hba.ne', one_mul]
  have hQbound := hbound Q hQdeg
  rw [hI1] at hQbound
  have h1 : K * ∫ t in (0 : ℝ)..1, ‖Q.eval (t : ℂ)‖ =
      K / (b - a) * ∫ x in a..b, ‖P.eval (x : ℂ)‖ := by
    rw [← hI0]; field_simp [hba.ne']
  linarith

theorem w_main :
    ∀ (U : Set ℂ), IsOpen U → Complex.ofReal '' Set.Icc (0 : ℝ) 1 ⊆ U →
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
      ∃ C : ℝ, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        (∫ x in a..b, ‖deriv f (x : ℂ)‖) ≤ C / (b - a) * ∫ x in a..b, ‖f (x : ℂ)‖ := by
  intro U hU hKU f hf
  let Kset : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact Kset := isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨r, hr, hthick⟩ := hK_compact.exists_thickening_subset_open hU hKU
  let V : Set ℂ := ⋃ t ∈ Set.Icc (0 : ℝ) 1, Metric.ball (t : ℂ) r
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hKV : Kset ⊆ V := by
    rintro _ ⟨t, ht, rfl⟩
    exact Set.mem_biUnion ht (Metric.mem_ball_self hr)
  have hVU : V ⊆ U := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.1 hz
    exact hthick (Metric.mem_thickening_iff.2 ⟨(t : ℂ), ⟨t, ht, rfl⟩, hzt⟩)
  have hV_conv : Convex ℝ V := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    obtain ⟨t₁, ht₁, hzt₁⟩ := Set.mem_iUnion₂.1 hz₁
    obtain ⟨t₂, ht₂, hzt₂⟩ := Set.mem_iUnion₂.1 hz₂
    refine Set.mem_biUnion (x := a * t₁ + b * t₂)
      ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hzt₁ hzt₂ ⊢
    have hlin : (a • z₁ + b • z₂) - ((a * t₁ + b * t₂ : ℝ) : ℂ) =
        a • (z₁ - (t₁ : ℂ)) + b • (z₂ - (t₂ : ℂ)) := by
      simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]; ring
    rw [hlin]
    calc ‖a • (z₁ - (t₁ : ℂ)) + b • (z₂ - (t₂ : ℂ))‖
        ≤ ‖a • (z₁ - (t₁ : ℂ))‖ + ‖b • (z₂ - (t₂ : ℂ))‖ := norm_add_le _ _
      _ = a * ‖z₁ - (t₁ : ℂ)‖ + b * ‖z₂ - (t₂ : ℂ)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * r + b * r := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1; linarith
          · rcases eq_or_lt_of_le hb with rfl | hb'
            · have ha1 : a = 1 := by linarith
              subst ha1; linarith
            · nlinarith
      _ = r := by nlinarith
  have hV_pre : IsPreconnected V := hV_conv.isPreconnected
  have hfV : DifferentiableOn ℂ f V := hf.mono hVU
  by_cases hzero : ∀ z ∈ V, f z = 0
  · refine ⟨0, fun a b ha hab hb => ?_⟩
    have hderiv0 : ∀ x ∈ Set.Icc a b, deriv f (x : ℂ) = 0 := fun x hx => by
      have hxV : (x : ℂ) ∈ V := hKV ⟨x, ⟨le_trans ha hx.1, le_trans hx.2 hb⟩, rfl⟩
      have hev : f =ᶠ[𝓝 (x : ℂ)] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hV_open.mem_nhds hxV) hzero
      rw [hev.deriv_eq, deriv_const]
    have hL : ∫ x in a..b, ‖deriv f (x : ℂ)‖ = 0 := by
      have hcongr : ∫ x in a..b, ‖deriv f (x : ℂ)‖ = ∫ _x in a..b, (0 : ℝ) :=
        intervalIntegral.integral_congr fun x hx => by
          rw [uIcc_of_le hab.le] at hx
          rw [hderiv0 x hx, norm_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hL, zero_div, zero_mul]
  · push Not at hzero
    obtain ⟨z₀, hz₀V, hfz₀⟩ := hzero
    have hZ_fin : {z ∈ Kset | f z = 0}.Finite := by
      by_contra hinf
      obtain ⟨w, hwK, hwacc⟩ :=
        Set.Infinite.exists_accPt_of_subset_isCompact hinf hK_compact (fun _ h => h.1)
      have hfreq : ∃ᶠ z in 𝓝[≠] w, f z = 0 := by
        rw [frequently_nhdsWithin_iff]
        exact (accPt_iff_frequently.1 hwacc).mono fun _ h => ⟨h.2.2, h.1⟩
      have heq0 : EqOn f 0 V :=
        (hfV.analyticOnNhd hV_open).eqOn_zero_of_preconnected_of_frequently_eq_zero
          hV_pre (hKV hwK) hfreq
      exact hfz₀ (heq0 hz₀V)
    obtain ⟨P, g, hgV, hgZ, hfg, hg_pres⟩ :=
      factor_zeros_finset hV_open hV_pre hZ_fin.toFinset
        (fun w hw => hKV (hZ_fin.mem_toFinset.1 hw).1) f hfV ⟨z₀, hz₀V, hfz₀⟩
    have hgK_nz : ∀ x ∈ Set.Icc (0 : ℝ) 1, g (x : ℂ) ≠ 0 := by
      intro x hx
      by_cases hfx : f (x : ℂ) = 0
      · exact hgZ (x : ℂ) (hZ_fin.mem_toFinset.2 ⟨⟨x, hx, rfl⟩, hfx⟩)
      · refine hg_pres (x : ℂ) ?_ hfx
        intro hmem
        exact hfx (hZ_fin.mem_toFinset.1 hmem).2
    have hg_cont : ContinuousOn (fun x : ℝ => ‖g (x : ℂ)‖) (Set.Icc 0 1) :=
      (continuous_norm.continuousOn.comp
        (hgV.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun x hx => hKV ⟨x, hx, rfl⟩))
        (mapsTo_univ _ _))
    have hdgV : DifferentiableOn ℂ (deriv g) V := hgV.deriv hV_open
    have hdg_cont : ContinuousOn (fun x : ℝ => ‖deriv g (x : ℂ)‖) (Set.Icc 0 1) :=
      (continuous_norm.continuousOn.comp
        (hdgV.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun x hx => hKV ⟨x, hx, rfl⟩))
        (mapsTo_univ _ _))
    obtain ⟨x_min, hx_min, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.2 (by norm_num : (0 : ℝ) ≤ 1)) hg_cont
    obtain ⟨x_max, hx_max, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 (by norm_num : (0 : ℝ) ≤ 1)) hg_cont
    obtain ⟨x_dmax, hx_dmax, hdmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 (by norm_num : (0 : ℝ) ≤ 1)) hdg_cont
    set m_g := ‖g (x_min : ℂ)‖
    set M_g := ‖g (x_max : ℂ)‖
    set M_dg := ‖deriv g (x_dmax : ℂ)‖
    have hm_pos : 0 < m_g := norm_pos_iff.2 (hgK_nz x_min hx_min)
    have hMg_nn : 0 ≤ M_g := norm_nonneg _
    have hMdg_nn : 0 ≤ M_dg := norm_nonneg _
    obtain ⟨K_P, hKP_nn, hKP⟩ := poly_reverse_sobolev_interval P
    refine ⟨(M_g * K_P + M_dg) / m_g, fun a b ha hab hb => ?_⟩
    have hba_pos : 0 < b - a := sub_pos.2 hab
    have hba_le1 : b - a ≤ 1 := by linarith
    have hab_sub : Set.Icc a b ⊆ Set.Icc 0 1 := fun x hx => ⟨le_trans ha hx.1, le_trans hx.2 hb⟩
    have hderiv_f : ∀ x ∈ Set.Icc a b,
        deriv f (x : ℂ) = (derivative P).eval (x : ℂ) * g (x : ℂ) + P.eval (x : ℂ) * deriv g (x : ℂ) := by
      intro x hx
      have hxV : (x : ℂ) ∈ V := hKV ⟨x, hab_sub hx, rfl⟩
      have hdg_at : HasDerivAt g (deriv g (x : ℂ)) (x : ℂ) :=
        (hgV.differentiableAt (hV_open.mem_nhds hxV)).hasDerivAt
      have hdP_at : HasDerivAt (fun z => P.eval z) ((derivative P).eval (x : ℂ)) (x : ℂ) :=
        P.hasDerivAt (x : ℂ)
      have hfeq : f = fun z => P.eval z * g z := funext hfg
      rw [hfeq]
      exact (hdP_at.mul hdg_at).deriv
    have hpt_df : ∀ x ∈ Set.Icc a b,
        ‖deriv f (x : ℂ)‖ ≤ M_g * ‖(derivative P).eval (x : ℂ)‖ + M_dg * ‖P.eval (x : ℂ)‖ := by
      intro x hx
      rw [hderiv_f x hx]
      have hgx : ‖g (x : ℂ)‖ ≤ M_g := hmax (hab_sub hx)
      have hdgx : ‖deriv g (x : ℂ)‖ ≤ M_dg := hdmax (hab_sub hx)
      calc ‖(derivative P).eval (x : ℂ) * g (x : ℂ) + P.eval (x : ℂ) * deriv g (x : ℂ)‖
          ≤ ‖(derivative P).eval (x : ℂ) * g (x : ℂ)‖ + ‖P.eval (x : ℂ) * deriv g (x : ℂ)‖ :=
            norm_add_le _ _
        _ = ‖(derivative P).eval (x : ℂ)‖ * ‖g (x : ℂ)‖ + ‖P.eval (x : ℂ)‖ * ‖deriv g (x : ℂ)‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ ‖(derivative P).eval (x : ℂ)‖ * M_g + ‖P.eval (x : ℂ)‖ * M_dg :=
            add_le_add (mul_le_mul_of_nonneg_left hgx (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hdgx (norm_nonneg _))
        _ = M_g * ‖(derivative P).eval (x : ℂ)‖ + M_dg * ‖P.eval (x : ℂ)‖ := by ring
    have hpt_f : ∀ x ∈ Set.Icc a b, m_g * ‖P.eval (x : ℂ)‖ ≤ ‖f (x : ℂ)‖ := by
      intro x hx
      rw [hfg (x : ℂ), norm_mul, mul_comm m_g]
      exact mul_le_mul_of_nonneg_left (hmin (hab_sub hx)) (norm_nonneg _)
    have hint_df : IntervalIntegrable (fun x : ℝ => ‖deriv f (x : ℂ)‖) MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab.le]
      exact continuous_norm.continuousOn.comp
        ((hfV.deriv hV_open).continuousOn.comp Complex.continuous_ofReal.continuousOn
          (fun x hx => hKV ⟨x, hab_sub hx, rfl⟩))
        (mapsTo_univ _ _)
    have hint_f : IntervalIntegrable (fun x : ℝ => ‖f (x : ℂ)‖) MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab.le]
      exact continuous_norm.continuousOn.comp
        (hfV.continuousOn.comp Complex.continuous_ofReal.continuousOn
          (fun x hx => hKV ⟨x, hab_sub hx, rfl⟩))
        (mapsTo_univ _ _)
    have hint_P : IntervalIntegrable (fun x : ℝ => ‖P.eval (x : ℂ)‖) MeasureTheory.volume a b :=
      (continuous_norm.comp ((Polynomial.continuous_aeval P).comp Complex.continuous_ofReal)).intervalIntegrable _ _
    have hint_dP : IntervalIntegrable (fun x : ℝ => ‖(derivative P).eval (x : ℂ)‖) MeasureTheory.volume a b :=
      (continuous_norm.comp ((Polynomial.continuous_aeval (derivative P)).comp Complex.continuous_ofReal)).intervalIntegrable _ _
    have hI_df : ∫ x in a..b, ‖deriv f (x : ℂ)‖ ≤
        M_g * (∫ x in a..b, ‖(derivative P).eval (x : ℂ)‖) +
          M_dg * (∫ x in a..b, ‖P.eval (x : ℂ)‖) := by
      calc ∫ x in a..b, ‖deriv f (x : ℂ)‖
          ≤ ∫ x in a..b, (M_g * ‖(derivative P).eval (x : ℂ)‖ + M_dg * ‖P.eval (x : ℂ)‖) :=
            intervalIntegral.integral_mono_on hab.le hint_df
              ((hint_dP.const_mul M_g).add (hint_P.const_mul M_dg)) hpt_df
        _ = M_g * (∫ x in a..b, ‖(derivative P).eval (x : ℂ)‖) +
              M_dg * (∫ x in a..b, ‖P.eval (x : ℂ)‖) := by
            rw [intervalIntegral.integral_add (hint_dP.const_mul M_g) (hint_P.const_mul M_dg),
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hI_f : m_g * (∫ x in a..b, ‖P.eval (x : ℂ)‖) ≤ ∫ x in a..b, ‖f (x : ℂ)‖ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hab.le (hint_P.const_mul m_g) hint_f hpt_f
    have hIP_nn : 0 ≤ ∫ x in a..b, ‖P.eval (x : ℂ)‖ :=
      intervalIntegral.integral_nonneg hab.le (fun _ _ => norm_nonneg _)
    have h1_le_inv : (1 : ℝ) ≤ 1 / (b - a) := (le_div_iff₀ hba_pos).2 (by linarith)
    have hP_step := hKP a b hab
    calc ∫ x in a..b, ‖deriv f (x : ℂ)‖
        ≤ M_g * (K_P / (b - a) * ∫ x in a..b, ‖P.eval (x : ℂ)‖) +
            M_dg * (1 / (b - a) * ∫ x in a..b, ‖P.eval (x : ℂ)‖) := by
          have h1 := mul_le_mul_of_nonneg_left hP_step hMg_nn
          have h2 : M_dg * ∫ x in a..b, ‖P.eval (x : ℂ)‖ ≤
              M_dg * (1 / (b - a) * ∫ x in a..b, ‖P.eval (x : ℂ)‖) := by
            have := mul_le_mul_of_nonneg_right h1_le_inv hIP_nn
            rw [one_mul] at this
            exact mul_le_mul_of_nonneg_left this hMdg_nn
          linarith
      _ = ((M_g * K_P + M_dg) / m_g) / (b - a) * (m_g * ∫ x in a..b, ‖P.eval (x : ℂ)‖) := by
          field_simp [hm_pos.ne', hba_pos.ne']
      _ ≤ ((M_g * K_P + M_dg) / m_g) / (b - a) * ∫ x in a..b, ‖f (x : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hI_f (by positivity)

end OMA.S_mo_439821

theorem OMA.solution : type_of% @OMA.S_mo_439821.main := OMA.S_mo_439821.w_main
