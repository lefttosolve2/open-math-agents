import OMAStatements.S_mo_477970

open MeasureTheory OMA.S_mo_477970

private lemma phi_nonneg (t : ℝ) : 0 ≤ Φ t := by
  unfold Φ
  linarith [Real.one_le_exp (abs_nonneg t)]

private lemma phi_neg (t : ℝ) : Φ (-t) = Φ t := by
  simp [Φ]

private lemma phi_zero : Φ 0 = 0 := by
  simp [Φ]

private lemma phi_mono_abs {a b : ℝ} (h : |a| ≤ |b|) : Φ a ≤ Φ b := by
  unfold Φ
  linarith [Real.exp_le_exp.mpr h]

private lemma phi_convex {θ a b : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Φ (θ * a + (1 - θ) * b) ≤ θ * Φ a + (1 - θ) * Φ b := by
  have habs : |θ * a + (1 - θ) * b| ≤ θ * |a| + (1 - θ) * |b| := by
    calc |θ * a + (1 - θ) * b| ≤ |θ * a| + |(1 - θ) * b| := abs_add_le _ _
      _ = θ * |a| + (1 - θ) * |b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hθ0, abs_of_nonneg (sub_nonneg.mpr hθ1)]
  have hexp : Real.exp (θ * |a| + (1 - θ) * |b|) ≤ θ * Real.exp |a| + (1 - θ) * Real.exp |b| := by
    have h := convexOn_exp.2 (Set.mem_univ |a|) (Set.mem_univ |b|) hθ0 (by linarith : 0 ≤ 1 - θ) (by ring)
    simpa [smul_eq_mul] using h
  unfold Φ
  linarith [Real.exp_le_exp.mpr habs]

private lemma mu_univ : μ Set.univ = 1 := by
  simp [μ, Real.volume_Icc]

private lemma mu_isProb : IsProbabilityMeasure μ := ⟨mu_univ⟩

private lemma lux_zero (k : ℝ) (hk : 0 < k) : k ∈ lux (0 : ℝ →ₘ[μ] ℝ) := by
  refine ⟨hk, ?_⟩
  have hae : (fun x => ENNReal.ofReal (Φ (((0 : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k))) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [AEEqFun.coeFn_zero (α := ℝ) (β := ℝ) (μ := μ)] with x hx
    simp [hx, phi_zero]
  rw [lintegral_congr_ae hae]
  simp

private lemma lnorm_nonneg (f : ℝ →ₘ[μ] ℝ) : 0 ≤ lnorm f :=
  Real.sInf_nonneg fun _ hk => le_of_lt hk.1

private lemma lux_bddBelow (f : ℝ →ₘ[μ] ℝ) : BddBelow (lux f) :=
  ⟨0, fun _ hk => le_of_lt hk.1⟩

private lemma lnorm_zero : lnorm (0 : ℝ →ₘ[μ] ℝ) = 0 := by
  apply le_antisymm _ (lnorm_nonneg 0)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  exact csInf_le (lux_bddBelow 0) (lux_zero ε hε)

private lemma lux_neg {f : ℝ →ₘ[μ] ℝ} {k : ℝ} (hk : k ∈ lux f) : k ∈ lux (-f) := by
  refine ⟨hk.1, ?_⟩
  have hae : (fun x => ENNReal.ofReal (Φ (((-f : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k))) =ᵐ[μ]
      (fun x => ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k))) := by
    filter_upwards [AEEqFun.coeFn_neg f] with x hx
    rw [hx, Pi.neg_apply, neg_div, phi_neg]
  rw [lintegral_congr_ae hae]
  exact hk.2

private lemma lnorm_neg (f : ℝ →ₘ[μ] ℝ) : lnorm (-f) = lnorm f := by
  unfold lnorm
  congr 1
  ext k
  exact ⟨fun hk => by simpa using lux_neg hk, lux_neg⟩

private lemma lux_smul_pos {c : ℝ} (hc : 0 < c) {f : ℝ →ₘ[μ] ℝ} {k : ℝ} (hk : k ∈ lux f) :
    c * k ∈ lux (c • f) := by
  refine ⟨mul_pos hc hk.1, ?_⟩
  have hae : (fun x => ENNReal.ofReal (Φ (((c • f : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / (c * k)))) =ᵐ[μ]
      (fun x => ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k))) := by
    filter_upwards [AEEqFun.coeFn_smul c f] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ (ne_of_gt hc)]
  rw [lintegral_congr_ae hae]
  exact hk.2

private lemma lux_smul {c : ℝ} {f : ℝ →ₘ[μ] ℝ} (hf : (lux f).Nonempty) :
    (lux (c • f)).Nonempty := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · obtain ⟨k, hk⟩ := hf
    have h1 : (-c) * k ∈ lux ((-c) • f) := lux_smul_pos (neg_pos.mpr hc) hk
    have h2 : (-c) * k ∈ lux (c • f) := by
      simpa [neg_smul] using lux_neg h1
    exact ⟨(-c) * k, h2⟩
  · simpa using ⟨1, lux_zero 1 one_pos⟩
  · obtain ⟨k, hk⟩ := hf
    exact ⟨c * k, lux_smul_pos hc hk⟩

private lemma lnorm_smul_pos {c : ℝ} (hc : 0 < c) {f : ℝ →ₘ[μ] ℝ} (hf : (lux f).Nonempty) :
    lnorm (c • f) = c * lnorm f := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk, hkle⟩ := Real.lt_sInf_add_pos hf (div_pos hε hc)
    change k < lnorm f + ε / c at hkle
    have h1 : lnorm (c • f) ≤ c * k := csInf_le (lux_bddBelow _) (lux_smul_pos hc hk)
    have h2 : c * k < c * (lnorm f + ε / c) := mul_lt_mul_of_pos_left hkle hc
    have h3 : c * (lnorm f + ε / c) = c * lnorm f + ε := by field_simp
    linarith
  · have hcf : (lux (c • f)).Nonempty := lux_smul hf
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk, hkle⟩ := Real.lt_sInf_add_pos hcf hε
    change k < lnorm (c • f) + ε at hkle
    have hk' : c⁻¹ * k ∈ lux f := by
      have := lux_smul_pos (inv_pos.mpr hc) hk
      rwa [inv_smul_smul₀ (ne_of_gt hc)] at this
    have h1 : lnorm f ≤ c⁻¹ * k := csInf_le (lux_bddBelow _) hk'
    have h2 : c * lnorm f ≤ k := by
      calc c * lnorm f ≤ c * (c⁻¹ * k) := mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
        _ = k := by field_simp
    linarith

private lemma lux_add {f g : ℝ →ₘ[μ] ℝ} {k₁ k₂ : ℝ} (h₁ : k₁ ∈ lux f) (h₂ : k₂ ∈ lux g) :
    k₁ + k₂ ∈ lux (f + g) := by
  have hk1 : 0 < k₁ := h₁.1
  have hk2 : 0 < k₂ := h₂.1
  have hk12 : 0 < k₁ + k₂ := add_pos hk1 hk2
  refine ⟨hk12, ?_⟩
  set θ : ℝ := k₁ / (k₁ + k₂)
  have hθ0 : 0 ≤ θ := div_nonneg (le_of_lt hk1) (le_of_lt hk12)
  have hθ1 : θ ≤ 1 := (div_le_one hk12).mpr (by linarith)
  have h1mθ : 1 - θ = k₂ / (k₁ + k₂) := by
    have hne : k₁ + k₂ ≠ 0 := ne_of_gt hk12
    simp only [θ]
    field_simp
    ring
  have hae : (fun x => ENNReal.ofReal (Φ (((f + g : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / (k₁ + k₂)))) ≤ᵐ[μ]
      (fun x => ENNReal.ofReal θ * ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁)) +
        ENNReal.ofReal (1 - θ) * ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / k₂))) := by
    filter_upwards [AEEqFun.coeFn_add f g] with x hx
    have hdiv : ((f + g : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / (k₁ + k₂) =
        θ * ((f : ℝ → ℝ) x / k₁) + (1 - θ) * ((g : ℝ → ℝ) x / k₂) := by
      rw [hx, Pi.add_apply, h1mθ]
      have hne1 : k₁ ≠ 0 := ne_of_gt hk1
      have hne2 : k₂ ≠ 0 := ne_of_gt hk2
      have hne12 : k₁ + k₂ ≠ 0 := ne_of_gt hk12
      simp only [θ]
      field_simp
    rw [hdiv]
    have hconv := phi_convex hθ0 hθ1 (a := (f : ℝ → ℝ) x / k₁) (b := (g : ℝ → ℝ) x / k₂)
    calc ENNReal.ofReal (Φ (θ * ((f : ℝ → ℝ) x / k₁) + (1 - θ) * ((g : ℝ → ℝ) x / k₂)))
        ≤ ENNReal.ofReal (θ * Φ ((f : ℝ → ℝ) x / k₁) + (1 - θ) * Φ ((g : ℝ → ℝ) x / k₂)) :=
          ENNReal.ofReal_le_ofReal hconv
      _ = ENNReal.ofReal θ * ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁)) +
          ENNReal.ofReal (1 - θ) * ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / k₂)) := by
          rw [ENNReal.ofReal_add (mul_nonneg hθ0 (phi_nonneg _))
                (mul_nonneg (sub_nonneg.mpr hθ1) (phi_nonneg _)),
              ENNReal.ofReal_mul hθ0, ENNReal.ofReal_mul (sub_nonneg.mpr hθ1)]
  have hmeas_phi : Continuous Φ := by
    unfold Φ
    exact (Real.continuous_exp.comp continuous_abs).sub continuous_const
  have hm1 : AEMeasurable (fun x => ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁))) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hmeas_phi.measurable.comp_aemeasurable (f.aemeasurable.div_const k₁))
  calc ∫⁻ x, ENNReal.ofReal (Φ (((f + g : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / (k₁ + k₂))) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal θ * ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁)) +
          ENNReal.ofReal (1 - θ) * ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / k₂))) ∂μ :=
        lintegral_mono_ae hae
    _ = ENNReal.ofReal θ * (∫⁻ x, ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁)) ∂μ) +
        ENNReal.ofReal (1 - θ) * (∫⁻ x, ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / k₂)) ∂μ) := by
        rw [lintegral_add_left' (hm1.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal θ * 1 + ENNReal.ofReal (1 - θ) * 1 := by
        gcongr
        · exact h₁.2
        · exact h₂.2
    _ = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add hθ0 (sub_nonneg.mpr hθ1)]
        norm_num

private lemma lnorm_add {f g : ℝ →ₘ[μ] ℝ} (hf : (lux f).Nonempty) (hg : (lux g).Nonempty) :
    lnorm (f + g) ≤ lnorm f + lnorm g := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k₁, hk₁, hlt₁⟩ := Real.lt_sInf_add_pos hf (half_pos hε)
  obtain ⟨k₂, hk₂, hlt₂⟩ := Real.lt_sInf_add_pos hg (half_pos hε)
  change k₁ < lnorm f + ε / 2 at hlt₁
  change k₂ < lnorm g + ε / 2 at hlt₂
  have hle : lnorm (f + g) ≤ k₁ + k₂ := csInf_le (lux_bddBelow _) (lux_add hk₁ hk₂)
  linarith

private lemma lux_of_bdd {h : ℝ →ₘ[μ] ℝ} {M : ℝ} (hM : ∀ᵐ x ∂μ, |(h : ℝ → ℝ) x| ≤ M) :
    (lux h).Nonempty := by
  set k : ℝ := max 1 (2 * M)
  have hk : 0 < k := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨k, hk, ?_⟩
  have hae : (fun x => ENNReal.ofReal (Φ ((h : ℝ → ℝ) x / k))) ≤ᵐ[μ] fun _ => 1 := by
    filter_upwards [hM] with x hx
    have hdiv : |(h : ℝ → ℝ) x / k| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
      have h2M : 2 * M ≤ k := le_max_right _ _
      linarith
    have hphi : Φ ((h : ℝ → ℝ) x / k) ≤ 1 := by
      have hle := phi_mono_abs (a := (h : ℝ → ℝ) x / k) (b := 1 / 2)
        (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact hdiv)
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hphi_half : Φ (1 / 2 : ℝ) ≤ 1 := by
        unfold Φ
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith
      exact le_trans hle hphi_half
    exact ENNReal.ofReal_le_one.mpr hphi
  calc ∫⁻ x, ENNReal.ofReal (Φ ((h : ℝ → ℝ) x / k)) ∂μ
      ≤ ∫⁻ _, (1 : ENNReal) ∂μ := lintegral_mono_ae hae
    _ = 1 := by simp [mu_univ]

private def stepSet (m : ℕ) : Set ℝ :=
  Set.Ioc ((1 / 4 : ℝ) ^ (m + 1)) (2 * (1 / 4 : ℝ) ^ (m + 1))

private lemma stepSet_measurable (m : ℕ) : MeasurableSet (stepSet m) :=
  measurableSet_Ioc

private lemma stepSet_subset_Icc (m : ℕ) : stepSet m ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ (m + 1) := by positivity
  have hle : (1 / 4 : ℝ) ^ (m + 1) ≤ (1 / 4 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le m))
  exact ⟨by linarith [hx.1], by linarith [hx.2, hle]⟩

private lemma stepSet_pairwise_disjoint : Pairwise (Function.onFun Disjoint stepSet) := by
  intro m₁ m₂ hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact (this hne.symm (by omega)).symm
  change Disjoint (stepSet m₁) (stepSet m₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hpow : (1 / 4 : ℝ) ^ (m₂ + 1) ≤ (1 / 4 : ℝ) ^ (m₁ + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpow2 : (1 / 4 : ℝ) ^ (m₁ + 2) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (m₁ + 1) := by
    rw [pow_succ']
  have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ (m₁ + 1) := by positivity
  linarith [hx₁.1, hx₂.2, hpow, hpow2]

private lemma mu_stepSet (m : ℕ) : μ (stepSet m) = ENNReal.ofReal ((1 / 4 : ℝ) ^ (m + 1)) := by
  rw [μ, Measure.restrict_apply (stepSet_measurable m),
      Set.inter_eq_left.mpr (stepSet_subset_Icc m), stepSet, Real.volume_Ioc]
  congr 1
  ring

private noncomputable def f0Raw (x : ℝ) : ℝ :=
  ∑' m : ℕ, (stepSet m).indicator (fun _ => (m : ℝ) * Real.log 4) x

private lemma f0Raw_eq_on (m : ℕ) {x : ℝ} (hx : x ∈ stepSet m) :
    f0Raw x = (m : ℝ) * Real.log 4 := by
  unfold f0Raw
  rw [tsum_eq_single m]
  · simp [Set.indicator_of_mem hx]
  · intro k hk
    have hnot : x ∉ stepSet k := Set.disjoint_left.mp (stepSet_pairwise_disjoint hk.symm) hx
    simp [Set.indicator_of_notMem hnot]

private lemma f0Raw_eq_zero {x : ℝ} (hx : ∀ m, x ∉ stepSet m) : f0Raw x = 0 := by
  unfold f0Raw
  have h0 : (fun m : ℕ => (stepSet m).indicator (fun _ => (m : ℝ) * Real.log 4) x) = fun _ => 0 := by
    ext m
    simp [Set.indicator_of_notMem (hx m)]
  rw [h0, tsum_zero]

private lemma f0Raw_measurable : Measurable f0Raw := by
  have hpart : ∀ n : ℕ, Measurable (fun x =>
      ∑ m ∈ Finset.range n, (stepSet m).indicator (fun _ => (m : ℝ) * Real.log 4) x) :=
    fun n => Finset.measurable_sum _ fun m _ => measurable_const.indicator (stepSet_measurable m)
  refine measurable_of_tendsto_metrizable hpart (tendsto_pi_nhds.mpr fun x => ?_)
  by_cases hx : ∃ m, x ∈ stepSet m
  · obtain ⟨m₀, hm₀⟩ := hx
    rw [f0Raw_eq_on m₀ hm₀]
    refine tendsto_atTop_of_eventually_const (i₀ := m₀ + 1) fun n hn => ?_
    rw [Finset.sum_eq_single m₀]
    · simp [Set.indicator_of_mem hm₀]
    · intro k _ hk
      have hnot : x ∉ stepSet k := Set.disjoint_left.mp (stepSet_pairwise_disjoint hk.symm) hm₀
      simp [Set.indicator_of_notMem hnot]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · push_neg at hx
    rw [f0Raw_eq_zero hx]
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
    refine Finset.sum_eq_zero fun m _ => ?_
    simp [Set.indicator_of_notMem (hx m)]

private noncomputable def f0 : ℝ →ₘ[μ] ℝ :=
  AEEqFun.mk f0Raw f0Raw_measurable.aestronglyMeasurable

private lemma f0_in_lux_two : (2 : ℝ) ∈ lux f0 := by
  refine ⟨by norm_num, ?_⟩
  have hae : (fun x => ENNReal.ofReal (Φ ((f0 : ℝ → ℝ) x / 2))) =ᵐ[μ]
      (fun x => ENNReal.ofReal (Φ (f0Raw x / 2))) := by
    filter_upwards [AEEqFun.coeFn_mk f0Raw f0Raw_measurable.aestronglyMeasurable] with x hx
    dsimp only [f0]
    rw [hx]
  rw [lintegral_congr_ae hae]
  have hsupp : ∀ x, ENNReal.ofReal (Φ (f0Raw x / 2)) ≤
      ∑' m : ℕ, (stepSet m).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ m)) x := by
    intro x
    by_cases hx : ∃ m, x ∈ stepSet m
    · obtain ⟨m₀, hm₀⟩ := hx
      rw [f0Raw_eq_on m₀ hm₀]
      have hval : Φ ((m₀ : ℝ) * Real.log 4 / 2) ≤ (2 : ℝ) ^ m₀ := by
        have hpos : 0 ≤ (m₀ : ℝ) * Real.log 4 / 2 :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg m₀) (Real.log_nonneg (by norm_num))) (by norm_num)
        have hlog : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
          rw [this, Real.log_pow]; norm_num
        have hexp : Real.exp ((m₀ : ℝ) * Real.log 4 / 2) = (2 : ℝ) ^ m₀ := by
          rw [hlog]
          have : (m₀ : ℝ) * (2 * Real.log 2) / 2 = (m₀ : ℝ) * Real.log 2 := by ring
          rw [this, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        unfold Φ
        rw [abs_of_nonneg hpos, hexp]
        linarith
      calc ENNReal.ofReal (Φ ((m₀ : ℝ) * Real.log 4 / 2))
          ≤ ENNReal.ofReal ((2 : ℝ) ^ m₀) := ENNReal.ofReal_le_ofReal hval
        _ = (stepSet m₀).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ m₀)) x := by
          simp [Set.indicator_of_mem hm₀]
        _ ≤ ∑' m : ℕ, (stepSet m).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ m)) x :=
          ENNReal.le_tsum m₀
    · push_neg at hx
      rw [f0Raw_eq_zero hx, zero_div, phi_zero, ENNReal.ofReal_zero]
      exact bot_le
  calc ∫⁻ x, ENNReal.ofReal (Φ (f0Raw x / 2)) ∂μ
      ≤ ∫⁻ x, ∑' m : ℕ, (stepSet m).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ m)) x ∂μ :=
        lintegral_mono hsupp
    _ = ∑' m : ℕ, ∫⁻ x, (stepSet m).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ m)) x ∂μ :=
        lintegral_tsum fun m => (measurable_const.indicator (stepSet_measurable m)).aemeasurable
    _ = ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ m) * μ (stepSet m) := by
        congr 1; ext m; rw [lintegral_indicator (stepSet_measurable m), setLIntegral_const]
    _ = ∑' m : ℕ, ENNReal.ofReal ((1 / 4 : ℝ)) * (ENNReal.ofReal (1 / 2 : ℝ)) ^ m := by
        congr 1; ext m
        rw [mu_stepSet, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        rw [pow_succ']
        calc (2 : ℝ) ^ m * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m)
            = (1 / 4 : ℝ) * ((2 : ℝ) * (1 / 4 : ℝ)) ^ m := by rw [mul_pow]; ring
          _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by norm_num
    _ = ENNReal.ofReal (1 / 4 : ℝ) * ∑' m : ℕ, (ENNReal.ofReal (1 / 2 : ℝ)) ^ m :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (1 / 4 : ℝ) * (1 - ENNReal.ofReal (1 / 2 : ℝ))⁻¹ := by
        rw [ENNReal.tsum_geometric]
    _ ≤ 1 := by
        have hhalf : (1 : ENNReal) - ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
          norm_num
        rw [hhalf, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

private lemma one_le_lnorm_f0_sub_bdd {h : ℝ →ₘ[μ] ℝ} {M : ℝ}
    (hM : ∀ᵐ x ∂μ, |(h : ℝ → ℝ) x| ≤ M) :
    1 ≤ lnorm (f0 - h) := by
  have hne : (lux (f0 - h)).Nonempty := by
    have h1 : (lux f0).Nonempty := ⟨2, f0_in_lux_two⟩
    have h2 : (lux (-h)).Nonempty := by
      obtain ⟨k, hk⟩ := lux_of_bdd hM
      exact ⟨k, lux_neg hk⟩
    obtain ⟨k₁, hk₁⟩ := h1
    obtain ⟨k₂, hk₂⟩ := h2
    rw [sub_eq_add_neg]
    exact ⟨k₁ + k₂, lux_add hk₁ hk₂⟩
  refine le_csInf hne fun k hk => ?_
  by_contra hlt
  push_neg at hlt
  set M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hexp_pos : 0 < Real.exp (-M') := Real.exp_pos _
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (M' / Real.log 4)
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (Real.log (8 * Real.exp M') / Real.log 4)
  set m₀ : ℕ := max m₁ m₂
  have hm₀_log : ∀ m ≥ m₀, M' ≤ (m : ℝ) * Real.log 4 := fun m hm => by
    have h1 : M' / Real.log 4 < (m : ℝ) :=
      lt_of_lt_of_le hm₁ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hm))
    exact le_of_lt ((div_lt_iff₀ hlog4).mp h1)
  have hm₀_pow : ∀ m ≥ m₀, (1 / 4 : ℝ) ^ (m + 1) ≤ (1 / 8 : ℝ) * Real.exp (-M') := fun m hm => by
    have h1 : Real.log (8 * Real.exp M') / Real.log 4 < (m : ℝ) :=
      lt_of_lt_of_le hm₂ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hm))
    have h2 : Real.log (8 * Real.exp M') < (m : ℝ) * Real.log 4 := (div_lt_iff₀ hlog4).mp h1
    have h3 : 8 * Real.exp M' < (4 : ℝ) ^ m := by
      have := Real.exp_lt_exp.mpr h2
      rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num)] at this
      exact this
    have h4 : (1 / 4 : ℝ) ^ m < (1 / 8 : ℝ) * Real.exp (-M') := by
      rw [one_div, inv_pow, Real.exp_neg]
      have hpos1 : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
      have hpos2 : (0 : ℝ) < 8 * Real.exp M' := by positivity
      have := (inv_lt_inv₀ hpos1 hpos2).mpr h3
      linarith [show (8 * Real.exp M')⁻¹ = 1 / 8 * (Real.exp M')⁻¹ by ring]
    have h5 : (1 / 4 : ℝ) ^ (m + 1) ≤ (1 / 4 : ℝ) ^ m := by
      rw [pow_succ']
      nlinarith [show (0 : ℝ) < (1 / 4 : ℝ) ^ m by positivity]
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * Real.exp M')
  set c : ℝ := (1 / 8 : ℝ) * Real.exp (-M')
  have hc_pos : 0 < c := by positivity
  have hpiece : ∀ m ≥ m₀, ENNReal.ofReal c ≤
      ∫⁻ x in stepSet m, ENNReal.ofReal (Φ (((f0 - h : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k)) ∂μ := by
    intro m hm
    have hae : ∀ᵐ x ∂(μ.restrict (stepSet m)),
        ENNReal.ofReal (Real.exp (-M') * (4 : ℝ) ^ m - 1) ≤
          ENNReal.ofReal (Φ (((f0 - h : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k)) := by
      have h1 : ∀ᵐ x ∂μ, ((f0 - h : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x = f0Raw x - (h : ℝ → ℝ) x := by
        filter_upwards [AEEqFun.coeFn_sub f0 h,
          AEEqFun.coeFn_mk f0Raw f0Raw_measurable.aestronglyMeasurable] with x hx1 hx2
        rw [hx1, Pi.sub_apply]
        dsimp only [f0]
        rw [hx2]
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae hM,
        ae_restrict_mem (stepSet_measurable m)] with x hx_eq hx_bdd hx_mem
      rw [hx_eq, f0Raw_eq_on m hx_mem]
      have hxM : (h : ℝ → ℝ) x ≤ M' := le_trans (le_abs_self _) (le_trans hx_bdd (le_max_left _ _))
      have hnonneg : 0 ≤ (m : ℝ) * Real.log 4 - M' := by linarith [hm₀_log m hm]
      have hdiff : (m : ℝ) * Real.log 4 - M' ≤ (m : ℝ) * Real.log 4 - (h : ℝ → ℝ) x := by linarith
      have hdiv : (m : ℝ) * Real.log 4 - M' ≤ ((m : ℝ) * Real.log 4 - (h : ℝ → ℝ) x) / k := by
        rw [le_div_iff₀ hk.1]
        nlinarith
      have hphi : Real.exp (-M') * (4 : ℝ) ^ m - 1 ≤
          Φ (((m : ℝ) * Real.log 4 - (h : ℝ → ℝ) x) / k) := by
        have hexp : Real.exp ((m : ℝ) * Real.log 4 - M') = Real.exp (-M') * (4 : ℝ) ^ m := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num), mul_comm]
        unfold Φ
        have habs : (m : ℝ) * Real.log 4 - M' ≤ |((m : ℝ) * Real.log 4 - (h : ℝ → ℝ) x) / k| :=
          le_trans hdiv (le_abs_self _)
        linarith [Real.exp_le_exp.mpr habs, hexp]
      exact ENNReal.ofReal_le_ofReal hphi
    calc ENNReal.ofReal c
        ≤ ENNReal.ofReal (Real.exp (-M') * (4 : ℝ) ^ m - 1) * μ (stepSet m) := by
          rw [mu_stepSet, ← ENNReal.ofReal_mul]
          · refine ENNReal.ofReal_le_ofReal ?_
            have hpow_mul : (4 : ℝ) ^ m * (1 / 4 : ℝ) ^ (m + 1) = 1 / 4 := by
              rw [pow_succ', ← mul_assoc, mul_comm ((4 : ℝ) ^ m) (1 / 4 : ℝ), mul_assoc, ← mul_pow]
              norm_num
            have hmul : (Real.exp (-M') * (4 : ℝ) ^ m - 1) * (1 / 4 : ℝ) ^ (m + 1) =
                (1 / 4 : ℝ) * Real.exp (-M') - (1 / 4 : ℝ) ^ (m + 1) := by
              calc (Real.exp (-M') * (4 : ℝ) ^ m - 1) * (1 / 4 : ℝ) ^ (m + 1)
                  = Real.exp (-M') * ((4 : ℝ) ^ m * (1 / 4 : ℝ) ^ (m + 1)) - (1 / 4 : ℝ) ^ (m + 1) := by ring
                _ = (1 / 4 : ℝ) * Real.exp (-M') - (1 / 4 : ℝ) ^ (m + 1) := by rw [hpow_mul]; ring
            rw [hmul]
            have := hm₀_pow m hm
            linarith [show c = (1 / 8 : ℝ) * Real.exp (-M') from rfl]
          · have h1 : (4 : ℝ) ^ m * (1 / 4 : ℝ) ^ (m + 1) = 1 / 4 := by
              rw [pow_succ', ← mul_assoc, mul_comm ((4 : ℝ) ^ m) (1 / 4 : ℝ), mul_assoc, ← mul_pow]
              norm_num
            have h2 := hm₀_pow m hm
            have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ (m + 1) := by positivity
            have hmul_pos : 0 ≤ (Real.exp (-M') * (4 : ℝ) ^ m - 1) * (1 / 4 : ℝ) ^ (m + 1) := by
              have : (Real.exp (-M') * (4 : ℝ) ^ m - 1) * (1 / 4 : ℝ) ^ (m + 1) =
                  (1 / 4 : ℝ) * Real.exp (-M') - (1 / 4 : ℝ) ^ (m + 1) := by
                calc (Real.exp (-M') * (4 : ℝ) ^ m - 1) * (1 / 4 : ℝ) ^ (m + 1)
                    = Real.exp (-M') * ((4 : ℝ) ^ m * (1 / 4 : ℝ) ^ (m + 1)) - (1 / 4 : ℝ) ^ (m + 1) := by ring
                  _ = (1 / 4 : ℝ) * Real.exp (-M') - (1 / 4 : ℝ) ^ (m + 1) := by rw [h1]; ring
              linarith [show c = (1 / 8 : ℝ) * Real.exp (-M') from rfl]
            exact nonneg_of_mul_nonneg_left hmul_pos hpos
      _ = ∫⁻ _ in stepSet m, ENNReal.ofReal (Real.exp (-M') * (4 : ℝ) ^ m - 1) ∂μ := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in stepSet m, ENNReal.ofReal (Φ (((f0 - h : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k)) ∂μ :=
          lintegral_mono_ae hae
  set S : Finset ℕ := (Finset.range N).map ⟨(· + m₀), fun _ _ h => Nat.add_right_cancel h⟩
  have hsum : (N : ENNReal) * ENNReal.ofReal c ≤
      ∫⁻ x, ENNReal.ofReal (Φ (((f0 - h : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k)) ∂μ := by
    calc (N : ENNReal) * ENNReal.ofReal c
        = ∑ _m ∈ S, ENNReal.ofReal c := by simp [S]
      _ ≤ ∑ m ∈ S, ∫⁻ x in stepSet m,
            ENNReal.ofReal (Φ (((f0 - h : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k)) ∂μ := by
          refine Finset.sum_le_sum fun m hm => hpiece m ?_
          simp only [S, Finset.mem_map, Finset.mem_range] at hm
          obtain ⟨j, _, rfl⟩ := hm
          exact Nat.le_add_left m₀ j
      _ = ∫⁻ x in ⋃ m ∈ S, stepSet m,
            ENNReal.ofReal (Φ (((f0 - h : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k)) ∂μ := by
          symm
          exact lintegral_biUnion_finset
            (fun i _ j _ hij => stepSet_pairwise_disjoint hij)
            (fun i _ => stepSet_measurable i) _
      _ ≤ ∫⁻ x, ENNReal.ofReal (Φ (((f0 - h : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k)) ∂μ :=
          setLIntegral_le_lintegral _ _
  have hgt : (1 : ENNReal) < (N : ENNReal) * ENNReal.ofReal c := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN
    rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos hN_pos hc_pos)).mpr ?_
    have hprod : (N : ℝ) * c = (N : ℝ) / (8 * Real.exp M') := by
      simp only [c, Real.exp_neg]; ring
    rw [hprod, one_lt_div (by positivity)]
    exact hN
  exact not_lt_of_ge (le_trans hsum hk.2) hgt

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477970.main) := by
  intro hmain
  letI : IsProbabilityMeasure μ := mu_isProb
  let LΦ : Submodule ℝ (ℝ →ₘ[μ] ℝ) :=
    { carrier := {f | (lux f).Nonempty}
      zero_mem' := ⟨1, lux_zero 1 one_pos⟩
      add_mem' := fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ => ⟨k₁ + k₂, lux_add hk₁ hk₂⟩
      smul_mem' := fun c _ hf => lux_smul hf }
  let Bdd : Submodule ℝ LΦ :=
    { carrier := {f | ∃ M : ℝ, ∀ᵐ x ∂μ, |(f.1 : ℝ → ℝ) x| ≤ M}
      zero_mem' := ⟨0, by
        filter_upwards [AEEqFun.coeFn_zero (α := ℝ) (β := ℝ) (μ := μ)] with x hx
        change |((0 : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x| ≤ 0
        simp [hx]⟩
      add_mem' := fun {f g} ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩ => ⟨M₁ + M₂, by
        filter_upwards [AEEqFun.coeFn_add f.1 g.1, hM₁, hM₂] with x hx h1 h2
        change |((f.1 + g.1 : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x| ≤ M₁ + M₂
        rw [hx, Pi.add_apply]
        exact (abs_add_le _ _).trans (add_le_add h1 h2)⟩
      smul_mem' := fun c {f} ⟨M, hM⟩ => ⟨|c| * M, by
        filter_upwards [AEEqFun.coeFn_smul c f.1, hM] with x hx h1
        change |((c • f.1 : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x| ≤ |c| * M
        rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)⟩ }
  let f0L : LΦ := ⟨f0, ⟨2, f0_in_lux_two⟩⟩
  have hf0_not_bdd : f0L ∉ Bdd := by
    rintro ⟨M, hM⟩
    have h1 := one_le_lnorm_f0_sub_bdd hM
    rw [sub_self, lnorm_zero] at h1
    linarith
  let S : Submodule ℝ LΦ := Bdd ⊔ (Submodule.span ℝ {f0L})
  have hdisj : Disjoint Bdd (Submodule.span ℝ {f0L}) := by
    rw [Submodule.disjoint_def]
    intro x hxB hxS
    rw [Submodule.mem_span_singleton] at hxS
    obtain ⟨c, rfl⟩ := hxS
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hf0_not_bdd
      have := Bdd.smul_mem c⁻¹ hxB
      rwa [inv_smul_smul₀ hc] at this
  let ψ_span : Submodule.span ℝ {f0L} →ₗ[ℝ] ℝ :=
    { toFun := fun x => Classical.choose (Submodule.mem_span_singleton.mp x.2)
      map_add' := fun x y => by
        have hx := Classical.choose_spec (Submodule.mem_span_singleton.mp x.2)
        have hy := Classical.choose_spec (Submodule.mem_span_singleton.mp y.2)
        have hxy := Classical.choose_spec (Submodule.mem_span_singleton.mp (x + y).2)
        have hf0_ne : f0L ≠ 0 := fun h0 => hf0_not_bdd (h0 ▸ Bdd.zero_mem)
        have heq : (Classical.choose (Submodule.mem_span_singleton.mp (x + y).2) -
            (Classical.choose (Submodule.mem_span_singleton.mp x.2) +
             Classical.choose (Submodule.mem_span_singleton.mp y.2))) • f0L = 0 := by
          rw [sub_eq_add_neg, add_smul, neg_smul, add_smul, hxy, hx, hy, Submodule.coe_add, add_neg_cancel]
        rcases smul_eq_zero.mp heq with h0 | h0
        · linarith
        · exact absurd h0 hf0_ne
      map_smul' := fun r x => by
        have hx := Classical.choose_spec (Submodule.mem_span_singleton.mp x.2)
        have hrx := Classical.choose_spec (Submodule.mem_span_singleton.mp (r • x).2)
        have hf0_ne : f0L ≠ 0 := fun h0 => hf0_not_bdd (h0 ▸ Bdd.zero_mem)
        have heq : (Classical.choose (Submodule.mem_span_singleton.mp (r • x).2) -
            r * Classical.choose (Submodule.mem_span_singleton.mp x.2)) • f0L = 0 := by
          rw [sub_eq_add_neg, add_smul, neg_smul, mul_smul, hrx, hx, Submodule.coe_smul, add_neg_cancel]
        rcases smul_eq_zero.mp heq with h0 | h0
        · simp only [RingHom.id_apply, smul_eq_mul]; linarith
        · exact absurd h0 hf0_ne }
  have hψ_span_apply : ∀ c : ℝ, ψ_span ⟨c • f0L, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩ = c := by
    intro c
    have hc := Classical.choose_spec (Submodule.mem_span_singleton.mp
      (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩ : c • f0L ∈ Submodule.span ℝ {f0L}))
    have hf0_ne : f0L ≠ 0 := fun h0 => hf0_not_bdd (h0 ▸ Bdd.zero_mem)
    have heq : (Classical.choose (Submodule.mem_span_singleton.mp
        (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩ : c • f0L ∈ Submodule.span ℝ {f0L})) - c) • f0L = 0 := by
      rw [sub_eq_add_neg, add_smul, neg_smul, hc, add_neg_cancel]
    rcases smul_eq_zero.mp heq with h0 | h0
    · change Classical.choose _ = c; linarith
    · exact absurd h0 hf0_ne
  let eS : (Bdd × Submodule.span ℝ {f0L}) ≃ₗ[ℝ] S :=
    LinearEquiv.ofBijective
      ((Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right))
      ⟨by
        rw [injective_iff_map_eq_zero]
        rintro ⟨x, y⟩ hxy
        simp only [LinearMap.coprod_apply, Submodule.inclusion_apply] at hxy
        have hsum : (x : LΦ) + (y : LΦ) = 0 := congrArg Subtype.val hxy
        have hx_neg : (x : LΦ) = -(y : LΦ) := eq_neg_of_add_eq_zero_left hsum
        have hy_mem : (y : LΦ) ∈ Bdd := by
          have := Bdd.neg_mem x.2
          rwa [hx_neg, neg_neg] at this
        have hy0 : (y : LΦ) = 0 := Submodule.disjoint_def.mp hdisj _ hy_mem y.2
        have hx0 : (x : LΦ) = 0 := by rw [hx_neg, hy0, neg_zero]
        exact Prod.ext (Subtype.ext hx0) (Subtype.ext hy0),
       by
        rintro ⟨z, hz⟩
        obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩⟩
  let ψ : LΦ →ₗ.[ℝ] ℝ :=
    { domain := S
      toFun := ψ_span.comp ((LinearMap.snd ℝ Bdd (Submodule.span ℝ {f0L})).comp eS.symm.toLinearMap) }
  have hψ_val : ∀ (h : Bdd) (c : ℝ),
      ψ ⟨(h : LΦ) + c • f0L, Submodule.add_mem_sup h.2 (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)⟩ = c := by
    intro h c
    have heq : eS (h, ⟨c • f0L, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩) =
        ⟨(h : LΦ) + c • f0L, Submodule.add_mem_sup h.2 (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)⟩ := rfl
    change ψ_span ((LinearMap.snd ℝ Bdd (Submodule.span ℝ {f0L})) (eS.symm _)) = c
    rw [← heq, eS.symm_apply_apply]
    exact hψ_span_apply c
  have hψ_le : ∀ x : ψ.domain, ψ x ≤ lnorm x.1.1 := by
    intro x
    obtain ⟨h, hh, y, hy, hxy⟩ := Submodule.mem_sup.mp x.2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hx_eq : x = ⟨h + c • f0L, Submodule.add_mem_sup hh (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)⟩ :=
      Subtype.ext hxy.symm
    rw [hx_eq, hψ_val ⟨h, hh⟩ c]
    rcases le_or_gt c 0 with hc | hc
    · exact le_trans hc (lnorm_nonneg _)
    · obtain ⟨M, hM⟩ := hh
      have hneg : ∀ᵐ t ∂μ, |((-c⁻¹ • h.1 : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) t| ≤ c⁻¹ * M := by
        filter_upwards [AEEqFun.coeFn_smul (-c⁻¹) h.1, hM] with t ht1 ht2
        rw [ht1, Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hc)]
        exact mul_le_mul_of_nonneg_left ht2 (le_of_lt (inv_pos.mpr hc))
      have h1 : 1 ≤ lnorm (f0 - (-c⁻¹ • h.1)) := one_le_lnorm_f0_sub_bdd hneg
      have hrew : (h + c • f0L).1 = c • (f0 - (-c⁻¹ • h.1)) := by
        simp only [Submodule.coe_add, Submodule.coe_smul, f0L, sub_eq_add_neg, neg_smul, neg_neg,
          smul_add, smul_inv_smul₀ (ne_of_gt hc), add_comm]
      have hne_sub : (lux (f0 - (-c⁻¹ • h.1))).Nonempty := by
        have hmem : (f0L - (-c⁻¹) • h : LΦ).1 = f0 - (-c⁻¹ • h.1) := rfl
        rw [← hmem]
        exact (f0L - (-c⁻¹) • h).2
      rw [hrew, lnorm_smul_pos hc hne_sub]
      nlinarith
  obtain ⟨ψ', hψ'_ext, hψ'_le⟩ := exists_extension_of_le_sublinear ψ (fun x : LΦ => lnorm x.1)
    (fun c hc x => lnorm_smul_pos hc x.2)
    (fun x y => lnorm_add x.2 y.2)
    hψ_le
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl LΦ
  let proj : (ℝ →ₘ[μ] ℝ) →ₗ[ℝ] LΦ := LΦ.linearProjOfIsCompl Q hQ
  let φ : (ℝ →ₘ[μ] ℝ) →ₗ[ℝ] ℝ := ψ'.comp proj
  have hφ_on_LΦ : ∀ x : LΦ, φ x.1 = ψ' x := fun x => by
    simp only [φ, proj, LinearMap.comp_apply]
    exact congrArg ψ' (Submodule.linearProjOfIsCompl_apply_left hQ x)
  have hφ_bdd : ∃ C : ℝ, ∀ f : ℝ →ₘ[μ] ℝ, (lux f).Nonempty → |φ f| ≤ C * lnorm f := by
    refine ⟨1, fun f hf => ?_⟩
    rw [one_mul, abs_le]
    have hpos := hψ'_le ⟨f, hf⟩
    have hneg := hψ'_le (-⟨f, hf⟩)
    rw [map_neg] at hneg
    have hln : lnorm ((-⟨f, hf⟩ : LΦ).1) = lnorm f := lnorm_neg f
    rw [hln] at hneg
    have hval : φ f = ψ' ⟨f, hf⟩ := hφ_on_LΦ ⟨f, hf⟩
    exact ⟨by linarith, by linarith⟩
  obtain ⟨g, _, hg⟩ := hmain φ hφ_bdd
  have hφ_bdd_zero : ∀ h : Bdd, φ h.1.1 = 0 := fun h => by
    rw [hφ_on_LΦ h.1]
    have hx : (h.1 : LΦ) = (h.1 : LΦ) + (0 : ℝ) • f0L := by simp
    have hmem : (h.1 : LΦ) ∈ ψ.domain := Submodule.mem_sup_left h.2
    have h1 := hψ'_ext ⟨h.1, hmem⟩
    have h2 := hψ_val h 0
    have heq : (⟨h.1, hmem⟩ : ψ.domain) =
        ⟨(h : LΦ) + (0 : ℝ) • f0L, Submodule.add_mem_sup h.2 (Submodule.mem_span_singleton.mpr ⟨0, rfl⟩)⟩ := by
      ext; simp
    rw [heq, h2] at h1
    simpa using h1
  have hφ_f0 : φ f0 = 1 := by
    rw [hφ_on_LΦ f0L]
    have hmem : f0L ∈ ψ.domain := Submodule.mem_sup_right (Submodule.mem_span_singleton_self f0L)
    have h1 := hψ'_ext ⟨f0L, hmem⟩
    have h2 := hψ_val 0 1
    have heq : (⟨f0L, hmem⟩ : ψ.domain) =
        ⟨((0 : Bdd) : LΦ) + (1 : ℝ) • f0L,
          Submodule.add_mem_sup (0 : Bdd).2 (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)⟩ := by
      ext; simp
    rw [heq, h2] at h1
    simpa using h1
  set g₀ : ℝ → ℝ := g.aemeasurable.mk (g : ℝ → ℝ)
  have hg₀_meas : Measurable g₀ := g.aemeasurable.measurable_mk
  have hg₀_ae : (g : ℝ → ℝ) =ᵐ[μ] g₀ := g.aemeasurable.ae_eq_mk
  have hpos_zero : ∀ n : ℕ, μ {x | 1 / ((n : ℝ) + 1) ≤ g₀ x ∧ g₀ x ≤ (n : ℝ) + 1} = 0 := by
    intro n
    set E : Set ℝ := {x | 1 / ((n : ℝ) + 1) ≤ g₀ x ∧ g₀ x ≤ (n : ℝ) + 1}
    have hE_meas : MeasurableSet E :=
      (measurableSet_le measurable_const hg₀_meas).inter (measurableSet_le hg₀_meas measurable_const)
    let ind : ℝ →ₘ[μ] ℝ := AEEqFun.mk (E.indicator 1) (measurable_const.indicator hE_meas).aestronglyMeasurable
    have hind_bdd : ∀ᵐ x ∂μ, |(ind : ℝ → ℝ) x| ≤ 1 := by
      filter_upwards [AEEqFun.coeFn_mk (E.indicator (1 : ℝ → ℝ))
        (measurable_const.indicator hE_meas).aestronglyMeasurable] with x hx
      rw [hx]
      by_cases hxE : x ∈ E <;> simp [hxE]
    have hind_lux : (lux ind).Nonempty := lux_of_bdd hind_bdd
    have hzero : φ ind = 0 := hφ_bdd_zero ⟨⟨ind, hind_lux⟩, ⟨1, hind_bdd⟩⟩
    have hint_zero : ∫ x, (ind : ℝ → ℝ) x * (g : ℝ → ℝ) x ∂μ = 0 := by
      rw [← hg ind hind_lux, hzero]
    have hae_mul : (fun x => (ind : ℝ → ℝ) x * (g : ℝ → ℝ) x) =ᵐ[μ] E.indicator g₀ := by
      filter_upwards [AEEqFun.coeFn_mk (E.indicator (1 : ℝ → ℝ))
        (measurable_const.indicator hE_meas).aestronglyMeasurable, hg₀_ae] with x hx1 hx2
      rw [hx1, hx2]
      by_cases hxE : x ∈ E <;> simp [hxE]
    have hInt_E : Integrable (E.indicator g₀) μ := by
      refine (integrable_const ((n : ℝ) + 1)).mono'
        (hg₀_meas.indicator hE_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      by_cases hxE : x ∈ E
      · simp only [Set.indicator_of_mem hxE, Real.norm_eq_abs]
        have hpos : 0 ≤ g₀ x := le_trans (by positivity) hxE.1
        rw [abs_of_nonneg hpos]
        exact hxE.2
      · simp [Set.indicator_of_notMem hxE]; positivity
    have hInt_lb : Integrable (E.indicator (fun _ => 1 / ((n : ℝ) + 1))) μ :=
      (integrable_const _).indicator hE_meas
    have hle_int : (1 / ((n : ℝ) + 1)) * (μ E).toReal ≤ ∫ x, E.indicator g₀ x ∂μ := by
      have h1 : ∫ x, E.indicator (fun _ => 1 / ((n : ℝ) + 1)) x ∂μ ≤ ∫ x, E.indicator g₀ x ∂μ := by
        refine integral_mono hInt_lb hInt_E fun x => ?_
        by_cases hxE : x ∈ E
        · simp only [Set.indicator_of_mem hxE]; exact hxE.1
        · simp [Set.indicator_of_notMem hxE]
      rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm] at h1
      simpa [Measure.real] using h1
    rw [integral_congr_ae hae_mul] at hint_zero
    rw [hint_zero] at hle_int
    have htoReal0 : (μ E).toReal ≤ 0 := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    have htoReal_eq : (μ E).toReal = 0 := le_antisymm htoReal0 ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff (μ E)).mp htoReal_eq |>.resolve_right (measure_ne_top μ E)
  have hneg_zero : ∀ n : ℕ, μ {x | 1 / ((n : ℝ) + 1) ≤ -g₀ x ∧ -g₀ x ≤ (n : ℝ) + 1} = 0 := by
    intro n
    set E : Set ℝ := {x | 1 / ((n : ℝ) + 1) ≤ -g₀ x ∧ -g₀ x ≤ (n : ℝ) + 1}
    have hE_meas : MeasurableSet E :=
      (measurableSet_le measurable_const hg₀_meas.neg).inter
        (measurableSet_le hg₀_meas.neg measurable_const)
    let ind : ℝ →ₘ[μ] ℝ := AEEqFun.mk (E.indicator (fun _ => (-1 : ℝ)))
      (measurable_const.indicator hE_meas).aestronglyMeasurable
    have hind_bdd : ∀ᵐ x ∂μ, |(ind : ℝ → ℝ) x| ≤ 1 := by
      filter_upwards [AEEqFun.coeFn_mk (E.indicator (fun _ => (-1 : ℝ)))
        (measurable_const.indicator hE_meas).aestronglyMeasurable] with x hx
      rw [hx]
      by_cases hxE : x ∈ E <;> simp [hxE]
    have hind_lux : (lux ind).Nonempty := lux_of_bdd hind_bdd
    have hzero : φ ind = 0 := hφ_bdd_zero ⟨⟨ind, hind_lux⟩, ⟨1, hind_bdd⟩⟩
    have hint_zero : ∫ x, (ind : ℝ → ℝ) x * (g : ℝ → ℝ) x ∂μ = 0 := by
      rw [← hg ind hind_lux, hzero]
    have hae_mul : (fun x => (ind : ℝ → ℝ) x * (g : ℝ → ℝ) x) =ᵐ[μ] E.indicator (-g₀) := by
      filter_upwards [AEEqFun.coeFn_mk (E.indicator (fun _ => (-1 : ℝ)))
        (measurable_const.indicator hE_meas).aestronglyMeasurable, hg₀_ae] with x hx1 hx2
      rw [hx1, hx2]
      by_cases hxE : x ∈ E <;> simp [hxE]
    have hInt_E : Integrable (E.indicator (-g₀)) μ := by
      refine (integrable_const ((n : ℝ) + 1)).mono'
        (hg₀_meas.neg.indicator hE_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      by_cases hxE : x ∈ E
      · simp only [Set.indicator_of_mem hxE, Pi.neg_apply, Real.norm_eq_abs]
        have hpos : 0 ≤ -g₀ x := le_trans (by positivity) hxE.1
        rw [abs_of_nonneg hpos]
        exact hxE.2
      · simp [Set.indicator_of_notMem hxE]; positivity
    have hInt_lb : Integrable (E.indicator (fun _ => 1 / ((n : ℝ) + 1))) μ :=
      (integrable_const _).indicator hE_meas
    have hle_int : (1 / ((n : ℝ) + 1)) * (μ E).toReal ≤ ∫ x, E.indicator (-g₀) x ∂μ := by
      have h1 : ∫ x, E.indicator (fun _ => 1 / ((n : ℝ) + 1)) x ∂μ ≤ ∫ x, E.indicator (-g₀) x ∂μ := by
        refine integral_mono hInt_lb hInt_E fun x => ?_
        by_cases hxE : x ∈ E
        · simp only [Set.indicator_of_mem hxE, Pi.neg_apply]; exact hxE.1
        · simp [Set.indicator_of_notMem hxE]
      rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm] at h1
      simpa [Measure.real] using h1
    rw [integral_congr_ae hae_mul] at hint_zero
    rw [hint_zero] at hle_int
    have htoReal0 : (μ E).toReal ≤ 0 := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    have htoReal_eq : (μ E).toReal = 0 := le_antisymm htoReal0 ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff (μ E)).mp htoReal_eq |>.resolve_right (measure_ne_top μ E)
  have hg_zero : (g : ℝ → ℝ) =ᵐ[μ] 0 := by
    have hsub : {x | g₀ x ≠ 0} ⊆
        (⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) ≤ g₀ x ∧ g₀ x ≤ (n : ℝ) + 1}) ∪
        (⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) ≤ -g₀ x ∧ -g₀ x ≤ (n : ℝ) + 1}) := by
      intro x hx
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · right
        have hp : 0 < -g₀ x := neg_pos.mpr hlt
        obtain ⟨n₁, hn₁⟩ := exists_nat_gt (-g₀ x)
        obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((-g₀ x)⁻¹)
        refine Set.mem_iUnion.mpr ⟨max n₁ n₂, ?_, ?_⟩
        · have h1 : (-g₀ x)⁻¹ < ((max n₁ n₂ : ℕ) : ℝ) + 1 := by
            have := Nat.cast_le (α := ℝ).mpr (le_max_right n₁ n₂)
            linarith
          rw [one_div_le (by positivity) hp, one_div]
          exact le_of_lt h1
        · have := Nat.cast_le (α := ℝ).mpr (le_max_left n₁ n₂)
          linarith
      · left
        obtain ⟨n₁, hn₁⟩ := exists_nat_gt (g₀ x)
        obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((g₀ x)⁻¹)
        refine Set.mem_iUnion.mpr ⟨max n₁ n₂, ?_, ?_⟩
        · have h1 : (g₀ x)⁻¹ < ((max n₁ n₂ : ℕ) : ℝ) + 1 := by
            have := Nat.cast_le (α := ℝ).mpr (le_max_right n₁ n₂)
            linarith
          rw [one_div_le (by positivity) hgt, one_div]
          exact le_of_lt h1
        · have := Nat.cast_le (α := ℝ).mpr (le_max_left n₁ n₂)
          linarith
    have hmu0 : μ {x | g₀ x ≠ 0} = 0 := by
      refine measure_mono_null hsub ?_
      rw [measure_union_null_iff]
      exact ⟨measure_iUnion_null hpos_zero, measure_iUnion_null hneg_zero⟩
    have hg₀0 : g₀ =ᵐ[μ] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      exact hmu0
    exact hg₀_ae.trans hg₀0
  have hcontra : φ f0 = 0 := by
    rw [hg f0 ⟨2, f0_in_lux_two⟩]
    have hae0 : (fun x => (f0 : ℝ → ℝ) x * (g : ℝ → ℝ) x) =ᵐ[μ] 0 := by
      filter_upwards [hg_zero] with x hx
      simp [hx]
    rw [integral_congr_ae hae0]
    simp
  linarith
