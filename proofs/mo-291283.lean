import OMAStatements.S_mo_291283

open MeasureTheory Metric ENNReal Real

namespace OMA.P_mo_291283

private noncomputable def a (k : ℕ) : ℂ := ((2 : ℝ) ^ (-(k + 2 : ℤ)) : ℝ)

private noncomputable def c (k : ℕ) : ℝ := (1 / (8 * Real.log 2)) * (1 / 2 : ℝ) ^ k

private noncomputable def g (k : ℕ) (z : ℂ) : ℝ≥0∞ :=
  if z = a k then ⊤ else ENNReal.ofReal (-Real.log (‖z - a k‖ / 2))

private noncomputable def u (z : ℂ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (c k) * g k z

private lemma a_re_pos (k : ℕ) : 0 < (2 : ℝ) ^ (-(k + 2 : ℤ)) := by positivity

private lemma a_norm (k : ℕ) : ‖a k‖ = (2 : ℝ) ^ (-(k + 2 : ℤ)) := by
  simp [a]

private lemma a_norm_le_quarter (k : ℕ) : ‖a k‖ ≤ 1 / 4 := by
  rw [a_norm]
  have h : (-(k + 2 : ℤ)) ≤ (-2 : ℤ) := by omega
  calc (2 : ℝ) ^ (-(k + 2 : ℤ)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) h
    _ = 1 / 4 := by norm_num

private lemma c_pos (k : ℕ) : 0 < c k := by
  unfold c
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

private lemma norm_sub_a_lt_two {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (k : ℕ) :
    ‖z - a k‖ < 2 := by
  have hz' : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
  calc ‖z - a k‖ ≤ ‖z‖ + ‖a k‖ := norm_sub_le z (a k)
    _ < 1 + 1 / 4 := by linarith [a_norm_le_quarter k]
    _ < 2 := by norm_num

private lemma g_lowerSemicontinuous (k : ℕ) : LowerSemicontinuous (g k) := by
  intro z y hy
  by_cases hza : z = a k
  · subst hza
    have hy_top : y < ⊤ := by simpa [g] using hy
    let t : ℝ := y.toReal + 1
    have ht : y < ENNReal.ofReal t := by
      have hne : y ≠ ⊤ := hy_top.ne
      rw [← ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    have hδ : 0 < 2 * Real.exp (-t) := by positivity
    filter_upwards [Metric.ball_mem_nhds (a k) hδ] with w hw
    by_cases hwa : w = a k
    · simp [g, hwa, hy_top]
    · simp only [g, hwa, ↓reduceIte]
      have hpos : 0 < ‖w - a k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwa)
      have hlt : ‖w - a k‖ < 2 * Real.exp (-t) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hdiv : ‖w - a k‖ / 2 < Real.exp (-t) := by linarith
      have hlog : Real.log (‖w - a k‖ / 2) < -t := by
        calc Real.log (‖w - a k‖ / 2) < Real.log (Real.exp (-t)) :=
              Real.log_lt_log (by positivity) hdiv
          _ = -t := Real.log_exp (-t)
      exact lt_of_lt_of_le ht (ENNReal.ofReal_le_ofReal (by linarith))
  · have hne : ‖z - a k‖ / 2 ≠ 0 := by
      have : 0 < ‖z - a k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
      positivity
    have hcont1 : ContinuousAt (fun w : ℂ => ‖w - a k‖ / 2) z :=
      ((continuous_norm.comp (continuous_id.sub continuous_const)).div_const 2).continuousAt
    have hcont2 : ContinuousAt (fun w : ℂ => -Real.log (‖w - a k‖ / 2)) z :=
      (ContinuousAt.comp (g := Real.log) (f := fun w : ℂ => ‖w - a k‖ / 2)
        (Real.continuousAt_log hne) hcont1).neg
    have hcont : ContinuousAt (fun w : ℂ => ENNReal.ofReal (-Real.log (‖w - a k‖ / 2))) z :=
      ENNReal.continuous_ofReal.continuousAt.comp hcont2
    have hlt : y < ENNReal.ofReal (-Real.log (‖z - a k‖ / 2)) := by
      simpa [g, hza] using hy
    have hopen : {w : ℂ | w ≠ a k} ∈ nhds z := isOpen_ne.mem_nhds hza
    have hnhds : {w : ℂ | y < ENNReal.ofReal (-Real.log (‖w - a k‖ / 2))} ∈ nhds z :=
      hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hlt)
    filter_upwards [Filter.inter_mem hopen hnhds] with w ⟨hwa, hw⟩
    have hwa' : w ≠ a k := hwa
    show y < g k w
    simp only [g, hwa', ↓reduceIte]
    exact hw

private lemma lowerSemicontinuous_const_mul {f : ℂ → ℝ≥0∞} (hf : LowerSemicontinuous f)
    {r : ℝ≥0∞} (hr : r ≠ ⊤) : LowerSemicontinuous (fun z => r * f z) := by
  by_cases hr0 : r = 0
  · subst hr0
    simpa using lowerSemicontinuous_const
  · intro z y hy
    have hlt : y / r < f z :=
      (ENNReal.div_lt_iff (Or.inl hr0) (Or.inl hr)).mpr (by simpa [mul_comm] using hy)
    filter_upwards [hf z (y / r) hlt] with w hw
    exact ((ENNReal.div_lt_iff (Or.inl hr0) (Or.inl hr)).mp hw).trans_eq (mul_comm _ _)

private lemma u_lowerSemicontinuous : LowerSemicontinuous u := by
  have hu : u = fun z => ⨆ s : Finset ℕ, ∑ k ∈ s, ENNReal.ofReal (c k) * g k z := by
    ext z
    exact ENNReal.tsum_eq_iSup_sum
  rw [hu]
  refine lowerSemicontinuous_iSup fun s => ?_
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact lowerSemicontinuous_const
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (lowerSemicontinuous_const_mul (g_lowerSemicontinuous k) ENNReal.ofReal_ne_top).add ih

private lemma u_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < u z := by
  have h0 : 0 < ENNReal.ofReal (c 0) * g 0 z := by
    apply ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (c_pos 0)).ne'
    by_cases hza : z = a 0
    · simp [g, hza]
    · simp only [g, hza, ↓reduceIte]
      apply (ENNReal.ofReal_pos.mpr _).ne'
      have hlt : ‖z - a 0‖ / 2 < 1 := by linarith [norm_sub_a_lt_two hz 0]
      have hpos : 0 < ‖z - a 0‖ / 2 := by
        have := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
        positivity
      linarith [Real.log_neg hpos hlt]
  exact lt_of_lt_of_le h0 (ENNReal.le_tsum 0)

private lemma u_zero : u 0 = 1 := by
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal (c k) * g k 0 =
        ENNReal.ofReal (((k + 3 : ℝ) / 8) * (1 / 2 : ℝ) ^ k) := by
    intro k
    have hne : (0 : ℂ) ≠ a k := by
      intro h
      have := congrArg (fun w : ℂ => ‖w‖) h
      rw [norm_zero, a_norm] at this
      linarith [a_re_pos k]
    simp only [g, hne, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (le_of_lt (c_pos k))]
    congr 1
    have hnorm : ‖(0 : ℂ) - a k‖ / 2 = (2 : ℝ) ^ (-(k + 3 : ℤ)) := by
      rw [zero_sub, norm_neg, a_norm]
      have h1 : (-(k + 3 : ℤ)) = (-(k + 2 : ℤ)) - 1 := by omega
      rw [h1, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    rw [hnorm, Real.log_zpow]
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    unfold c
    push_cast
    field_simp [hlog]
  simp_rw [u, hterm]
  have hnonneg : ∀ k : ℕ, 0 ≤ ((k + 3 : ℝ) / 8) * (1 / 2 : ℝ) ^ k := fun k => by positivity
  have hsum1 : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 := by
    simpa [one_div] using hasSum_geometric_two
  have hsum2 : HasSum (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) 2 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  have hsum : HasSum (fun k : ℕ => ((k + 3 : ℝ) / 8) * (1 / 2 : ℝ) ^ k) 1 := by
    have hcomb := (hsum2.add (hsum1.mul_left 3)).div_const 8
    have hval : (2 + 3 * 2 : ℝ) / 8 = 1 := by norm_num
    rw [hval] at hcomb
    refine hcomb.congr_fun fun k => ?_
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

private lemma g_superMeanValue (k : ℕ) {c₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hsub : closedBall c₀ R ⊆ ball (0 : ℂ) 1) :
    (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), g k (circleMap c₀ R θ)) /
      ENNReal.ofReal (2 * Real.pi) ≤ g k c₀ := by
  by_cases hca : c₀ = a k
  · simp [g, hca]
  · have hpi : 0 < 2 * Real.pi := by positivity
    have hae : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))),
        g k (circleMap c₀ R θ) =
          ENNReal.ofReal (Real.log 2 - Real.log ‖circleMap c₀ R θ - a k‖) := by
      have hsubsing : ({θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | circleMap c₀ R θ = a k}).Subsingleton := by
        intro θ₁ h₁ θ₂ h₂
        have hinj : Set.InjOn (circleMap c₀ R) (Set.Ioc 0 (2 * Real.pi)) := by
          intro x hx y hy hxy
          have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
          have hexp : Complex.exp (x * Complex.I) = Complex.exp (y * Complex.I) := by
            have := congrArg (fun w : ℂ => (w - c₀) / (R : ℂ)) hxy
            simp only [circleMap, add_sub_cancel_left] at this
            rw [mul_div_cancel_left₀ _ hR_ne, mul_div_cancel_left₀ _ hR_ne] at this
            exact this
          rw [Complex.exp_eq_exp_iff_exists_int] at hexp
          rcases hexp with ⟨m, hm⟩
          have hreal : x = y + m * (2 * Real.pi) := by
            have := congrArg Complex.im hm
            simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero,
              Complex.add_im, Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat,
              Complex.im_ofNat] at this
            linarith
          have hm0 : m = 0 := by
            by_contra hm_ne
            rcases lt_or_gt_of_ne hm_ne with hlt | hgt
            · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
              nlinarith [hx.1, hy.2, Real.pi_pos]
            · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
              nlinarith [hx.2, hy.1, Real.pi_pos]
          simp [hm0] at hreal
          exact hreal
        exact hinj h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)
      have hmeas0 : volume ({θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | circleMap c₀ R θ = a k}) = 0 :=
        hsubsing.countable.measure_zero volume
      have hae_ne : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))),
          circleMap c₀ R θ ≠ a k := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        rw [Filter.Eventually, mem_ae_iff]
        have hset : {x | x ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) → circleMap c₀ R x ≠ a k}ᶜ =
            {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | circleMap c₀ R θ = a k} := by
          ext θ
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
          tauto
        rw [hset]
        exact hmeas0
      filter_upwards [hae_ne] with θ hne
      simp only [g, hne, ↓reduceIte]
      have hpos : 0 < ‖circleMap c₀ R θ - a k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      rw [Real.log_div hpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      ring_nf
    rw [lintegral_congr_ae hae]
    simp only [g, hca, ↓reduceIte]
    have hnonneg : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))),
        0 ≤ Real.log 2 - Real.log ‖circleMap c₀ R θ - a k‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
      have hmem : circleMap c₀ R θ ∈ closedBall c₀ R := by
        simp [mem_closedBall, dist_eq_norm, circleMap, abs_of_pos hR]
      have hlt : ‖circleMap c₀ R θ - a k‖ < 2 := norm_sub_a_lt_two (hsub hmem) k
      by_cases h0 : ‖circleMap c₀ R θ - a k‖ = 0
      · rw [h0, Real.log_zero, sub_zero]
        exact le_of_lt (Real.log_pos (by norm_num))
      · have hpos : 0 < ‖circleMap c₀ R θ - a k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        linarith [Real.log_lt_log hpos hlt]
    have hint_log : IntervalIntegrable (fun θ => Real.log ‖circleMap c₀ R θ - a k‖)
        volume 0 (2 * Real.pi) :=
      circleIntegrable_log_norm_sub_const R
    have hint : IntegrableOn (fun θ => Real.log 2 - Real.log ‖circleMap c₀ R θ - a k‖)
        (Set.Ioc 0 (2 * Real.pi)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp
        (intervalIntegrable_const.sub hint_log)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    rw [← intervalIntegral.integral_of_le hpi.le]
    rw [← ENNReal.ofReal_div_of_pos hpi]
    apply ENNReal.ofReal_le_ofReal
    have hca_pos : 0 < ‖c₀ - a k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hca)
    rw [Real.log_div hca_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    have havg : Real.log ‖c₀ - a k‖ ≤ circleAverage (fun z => Real.log ‖z - a k‖) c₀ R := by
      rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hR.ne']
      have hposlog : Real.log (R⁻¹ * ‖c₀ - a k‖) ≤ Real.posLog (R⁻¹ * ‖c₀ - a k‖) := by
        rw [Real.posLog_def]
        exact le_max_right 0 _
      have hmul : Real.log R + Real.log (R⁻¹ * ‖c₀ - a k‖) = Real.log ‖c₀ - a k‖ := by
        rw [Real.log_mul (inv_ne_zero hR.ne') hca_pos.ne', Real.log_inv]
        ring
      linarith
    have hcalc : (∫ θ in (0 : ℝ)..2 * Real.pi, (Real.log 2 - Real.log ‖circleMap c₀ R θ - a k‖)) /
        (2 * Real.pi) = Real.log 2 - circleAverage (fun z => Real.log ‖z - a k‖) c₀ R := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_log,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [Real.circleAverage_def, smul_eq_mul]
      field_simp [hpi.ne']
    rw [hcalc]
    linarith

private lemma u_superMeanValue :
    ∀ c₀ : ℂ, ∀ R : ℝ, 0 < R → closedBall c₀ R ⊆ ball (0 : ℂ) 1 →
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), u (circleMap c₀ R θ)) /
        ENNReal.ofReal (2 * Real.pi) ≤ u c₀ := by
  intro c₀ R hR hsub
  have hmeas : ∀ k : ℕ, Measurable (fun θ => ENNReal.ofReal (c k) * g k (circleMap c₀ R θ)) := by
    intro k
    have h1 : Measurable (g k) := (g_lowerSemicontinuous k).measurable
    have h2 : Measurable (circleMap c₀ R) := (continuous_circleMap c₀ R).measurable
    exact measurable_const.mul (h1.comp h2)
  have htsum : (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), u (circleMap c₀ R θ)) =
      ∑' k : ℕ, ENNReal.ofReal (c k) *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), g k (circleMap c₀ R θ) := by
    simp only [u]
    rw [lintegral_tsum (fun k => (hmeas k).aemeasurable)]
    congr 1
    ext k
    exact lintegral_const_mul (ENNReal.ofReal (c k))
      ((g_lowerSemicontinuous k).measurable.comp (continuous_circleMap c₀ R).measurable)
  rw [htsum, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [mul_assoc, ← div_eq_mul_inv]
  exact mul_le_mul_right (g_superMeanValue k hR hsub) _

private lemma S_val : (∑' k : ℕ, c k) = 1 / (4 * Real.log 2) := by
  have hsum : HasSum (fun k : ℕ => c k) ((1 / (8 * Real.log 2)) * 2) := by
    have h1 : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 := by
      simpa [one_div] using hasSum_geometric_two
    exact h1.mul_left (1 / (8 * Real.log 2))
  rw [hsum.tsum_eq]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog]
  ring

private lemma S_lt_one : (1 / (4 * Real.log 2) : ℝ) < 1 := by
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
      nlinarith [sq_nonneg (Real.exp (1 / 2 : ℝ)), Real.exp_add (1 / 2 : ℝ) (1 / 2 : ℝ),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    have := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have h4 : (1 : ℝ) < 4 * Real.log 2 := by linarith
  rw [div_lt_one (by linarith)]
  exact h4

private lemma S_pos : (0 : ℝ) < 1 / (4 * Real.log 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

private lemma ennExp_mono : Monotone OMA.S_mo_291283.ennExp := by
  intro x y hxy
  unfold OMA.S_mo_291283.ennExp
  by_cases hy : y = ⊤
  · simp [hy]
  · have hx : x ≠ ⊤ := ne_top_of_le_ne_top hy hxy
    simp only [hx, hy, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (ENNReal.toReal_mono hy hxy))

private lemma ennExp_iSup {ι : Type*} [Nonempty ι] {f : ι → ℝ≥0∞} :
    OMA.S_mo_291283.ennExp (⨆ i, f i) = ⨆ i, OMA.S_mo_291283.ennExp (f i) := by
  apply le_antisymm
  · by_cases htop : (⨆ i, f i) = ⊤
    · rw [htop]
      unfold OMA.S_mo_291283.ennExp
      simp only [↓reduceIte, top_le_iff]
      by_contra hne
      let M : ℝ := Real.log ((⨆ i, OMA.S_mo_291283.ennExp (f i)).toReal + 1) + 1
      have hle : ∀ i, f i ≤ ENNReal.ofReal (max M 0) := by
        intro i
        by_contra hgt
        push Not at hgt
        have h1 : OMA.S_mo_291283.ennExp (ENNReal.ofReal (max M 0)) ≤
            OMA.S_mo_291283.ennExp (f i) := ennExp_mono hgt.le
        have h2 : OMA.S_mo_291283.ennExp (f i) ≤ ⨆ j, OMA.S_mo_291283.ennExp (f j) :=
          le_iSup (fun j => OMA.S_mo_291283.ennExp (f j)) i
        have h3 : ENNReal.ofReal (Real.exp (max M 0)) ≤ ⨆ j, OMA.S_mo_291283.ennExp (f j) := by
          have h' := le_trans h1 h2
          unfold OMA.S_mo_291283.ennExp at h'
          rw [if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (le_max_right M 0)] at h'
          exact h'
        have h4 : Real.exp (max M 0) ≤ (⨆ j, OMA.S_mo_291283.ennExp (f j)).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal hne).mp h3
        have h5 : Real.exp M ≤ Real.exp (max M 0) := Real.exp_le_exp.mpr (le_max_left M 0)
        have h6 : (⨆ j, OMA.S_mo_291283.ennExp (f j)).toReal + 1 < Real.exp M := by
          have hpos : 0 < (⨆ j, OMA.S_mo_291283.ennExp (f j)).toReal + 1 := by positivity
          calc (⨆ j, OMA.S_mo_291283.ennExp (f j)).toReal + 1
              = Real.exp (Real.log ((⨆ j, OMA.S_mo_291283.ennExp (f j)).toReal + 1)) :=
                (Real.exp_log hpos).symm
            _ < Real.exp M := Real.exp_lt_exp.mpr (by linarith)
        linarith
      have : (⨆ i, f i) ≤ ENNReal.ofReal (max M 0) := iSup_le hle
      rw [htop] at this
      exact ENNReal.ofReal_ne_top (top_unique this)
    · have hfin : ∀ i, f i ≠ ⊤ := fun i => ne_top_of_le_ne_top htop (le_iSup f i)
      unfold OMA.S_mo_291283.ennExp
      simp only [htop, hfin, ↓reduceIte]
      have hsup_eq : (⨆ i, f i).toReal = ⨆ i, (f i).toReal := by
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          have hbdd : BddAbove (Set.range fun i => (f i).toReal) :=
            ⟨(⨆ i, f i).toReal, by rintro _ ⟨i, rfl⟩; exact ENNReal.toReal_mono htop (le_iSup f i)⟩
          have hle : ∀ i, f i ≤ ENNReal.ofReal (⨆ j, (f j).toReal) := fun i => by
            rw [← ENNReal.ofReal_toReal (hfin i)]
            exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd i)
          have hle' : (⨆ i, f i) ≤ ENNReal.ofReal (⨆ j, (f j).toReal) := iSup_le hle
          have := (ENNReal.le_ofReal_iff_toReal_le htop (by
            obtain ⟨i₀⟩ := ‹Nonempty ι›
            exact le_trans ENNReal.toReal_nonneg (le_ciSup hbdd i₀))).mp hle'
          linarith
        · exact ciSup_le fun i => ENNReal.toReal_mono htop (le_iSup f i)
      rw [hsup_eq]
      have hbdd : BddAbove (Set.range fun i => (f i).toReal) :=
        ⟨(⨆ i, f i).toReal, by rintro _ ⟨i, rfl⟩; exact ENNReal.toReal_mono htop (le_iSup f i)⟩
      refine le_of_forall_lt fun b hb => ?_
      have hb_ne : b ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hb le_top)
      have hb_lt : b.toReal < Real.exp (⨆ i, (f i).toReal) := by
        rw [← ENNReal.ofReal_toReal hb_ne] at hb
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp hb
      by_cases hb0 : b.toReal ≤ 0
      · obtain ⟨i₀⟩ := ‹Nonempty ι›
        refine lt_of_lt_of_le ?_ (le_iSup (fun j => ENNReal.ofReal (Real.exp (f j).toReal)) i₀)
        rw [← ENNReal.ofReal_toReal hb_ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (lt_of_le_of_lt hb0 (Real.exp_pos _))
      · push Not at hb0
        have hlog : Real.log b.toReal < ⨆ i, (f i).toReal := by
          have := Real.log_lt_log hb0 hb_lt
          rwa [Real.log_exp] at this
        rcases exists_lt_of_lt_ciSup hlog with ⟨i, hi⟩
        refine lt_of_lt_of_le ?_ (le_iSup (fun j => ENNReal.ofReal (Real.exp (f j).toReal)) i)
        rw [← ENNReal.ofReal_toReal hb_ne]
        refine (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr ?_
        calc b.toReal = Real.exp (Real.log b.toReal) := (Real.exp_log hb0).symm
          _ < Real.exp (f i).toReal := Real.exp_lt_exp.mpr hi
  · exact iSup_le fun i => ennExp_mono (le_iSup f i)

private lemma lintegral_abs_rpow_lt_top :
    (∫⁻ t in Set.Icc (-2 : ℝ) 2,
      ENNReal.ofReal ((2 : ℝ) ^ (1 / (4 * Real.log 2) : ℝ) * |t| ^ (-(1 / (4 * Real.log 2) : ℝ)))) < ⊤ := by
  set S : ℝ := 1 / (4 * Real.log 2)
  have hS1 : S < 1 := S_lt_one
  have hint1 : IntervalIntegrable (fun t : ℝ => t ^ (-S)) volume 0 2 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_abs1 : IntegrableOn (fun t : ℝ => |t| ^ (-S)) (Set.Ioc (0 : ℝ) 2) volume := by
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)).mp hint1
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioc
    rw [abs_of_pos ht.1]
  have hint_Icc1 : IntegrableOn (fun t : ℝ => |t| ^ (-S)) (Set.Icc (0 : ℝ) 2) volume :=
    by rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hint_abs1
  have hint_Icc2 : IntegrableOn (fun t : ℝ => |t| ^ (-S)) (Set.Icc (-2 : ℝ) 0) volume := by
    have hpres := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Icc (0 : ℝ) 2 = Set.Icc (-2 : ℝ) 0 := by
      ext t; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h := (hpres.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Icc (0 : ℝ) 2)).mpr hint_Icc1
    rw [hpre] at h
    simpa [Function.comp_def, abs_neg] using h
  have hint_Icc : IntegrableOn (fun t : ℝ => (2 : ℝ) ^ S * |t| ^ (-S)) (Set.Icc (-2 : ℝ) 2) volume := by
    have hunion : Set.Icc (-2 : ℝ) 2 = Set.Icc (-2 : ℝ) 0 ∪ Set.Icc (0 : ℝ) 2 :=
      (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hunion]
    exact (hint_Icc2.union hint_Icc1).const_mul _
  exact hint_Icc.lintegral_lt_top

private lemma lintegral_inv_norm_rpow_le (k : ℕ) :
    ∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal ((2 / ‖z - a k‖) ^ (1 / (4 * Real.log 2) : ℝ)) ≤
      2 * ∫⁻ t in Set.Icc (-2 : ℝ) 2,
        ENNReal.ofReal ((2 : ℝ) ^ (1 / (4 * Real.log 2) : ℝ) * |t| ^ (-(1 / (4 * Real.log 2) : ℝ))) := by
  set S : ℝ := 1 / (4 * Real.log 2)
  have hS0 : 0 < S := S_pos
  let box : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hsub_box : ball (0 : ℂ) 1 ⊆ Complex.measurableEquivRealProd ⁻¹' box := by
    intro z hz
    have hnorm : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
    constructor
    · exact abs_le.mp (le_trans (Complex.abs_re_le_norm z) hnorm.le)
    · exact abs_le.mp (le_trans (Complex.abs_im_le_norm z) hnorm.le)
  let φ : ℝ → ℝ≥0∞ := fun x =>
    if x = (a k).re then ⊤ else ENNReal.ofReal ((2 : ℝ) ^ S * |x - (a k).re| ^ (-S))
  have hstep1 : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((2 / ‖z - a k‖) ^ S) ≤
      ∫⁻ z in Complex.measurableEquivRealProd ⁻¹' box, φ z.re := by
    refine le_trans (lintegral_mono_set hsub_box) ?_
    refine lintegral_mono fun z => ?_
    by_cases hre : z.re = (a k).re
    · simp [φ, hre]
    · simp only [φ, hre, ↓reduceIte]
      apply ENNReal.ofReal_le_ofReal
      have hpos_re : 0 < |z.re - (a k).re| := abs_pos.mpr (sub_ne_zero.mpr hre)
      have hle_norm : |z.re - (a k).re| ≤ ‖z - a k‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - a k)
      have hpos_norm : 0 < ‖z - a k‖ := lt_of_lt_of_le hpos_re hle_norm
      rw [Real.div_rpow (by norm_num) hpos_norm.le, div_eq_mul_inv, ← Real.rpow_neg hpos_norm.le]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hpos_re hle_norm (by linarith)) (by positivity)
  have hstep2 : ∫⁻ z in Complex.measurableEquivRealProd ⁻¹' box, φ z.re =
      ∫⁻ p in box, φ p.1 := by
    have hpres := Complex.volume_preserving_equiv_real_prod
    exact hpres.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding (fun p => φ p.1) box
  have hmeas_φ : Measurable φ := by
    refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_id.sub measurable_const).abs.pow_const (-S)))
  have hstep3 : ∫⁻ p in box, φ p.1 =
      (∫⁻ x in Set.Icc (-1 : ℝ) 1, φ x) * volume (Set.Icc (-1 : ℝ) 1) := by
    have hprod : (volume : Measure (ℝ × ℝ)).restrict box =
        (volume.restrict (Set.Icc (-1 : ℝ) 1)).prod (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
      (Measure.prod_restrict (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)).symm
    rw [hprod]
    rw [lintegral_prod (f := fun p : ℝ × ℝ => φ p.1) (hmeas_φ.comp measurable_fst).aemeasurable]
    simp_rw [lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ hmeas_φ]
  have hvol : volume (Set.Icc (-1 : ℝ) 1) = 2 := by
    rw [Real.volume_Icc]
    norm_num
  have hstep4 : ∫⁻ x in Set.Icc (-1 : ℝ) 1, φ x ≤
      ∫⁻ t in Set.Icc (-2 : ℝ) 2, ENNReal.ofReal ((2 : ℝ) ^ S * |t| ^ (-S)) := by
    have hae : ∀ᵐ x ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
        φ x = ENNReal.ofReal ((2 : ℝ) ^ S * |x - (a k).re| ^ (-S)) := by
      have h0 : volume ({(a k).re} : Set ℝ) = 0 := volume_singleton
      have hne : ∀ᵐ x ∂volume, x ≠ (a k).re := by
        rw [Filter.Eventually, mem_ae_iff]
        simp [h0]
      filter_upwards [ae_restrict_of_ae hne] with x hx
      simp [φ, hx]
    rw [lintegral_congr_ae hae]
    have hshift : ∫⁻ x in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal ((2 : ℝ) ^ S * |x - (a k).re| ^ (-S)) =
        ∫⁻ t in (fun x => x - (a k).re) '' Set.Icc (-1 : ℝ) 1,
          ENNReal.ofReal ((2 : ℝ) ^ S * |t| ^ (-S)) := by
      have hpres_sub : MeasurePreserving (fun x : ℝ => x - (a k).re) volume volume :=
        measurePreserving_sub_right volume (a k).re
      have hemb : MeasurableEmbedding (fun x : ℝ => x - (a k).re) :=
        (Homeomorph.subRight (a k).re).measurableEmbedding
      have hpre : (fun x : ℝ => x - (a k).re) ⁻¹'
          ((fun x : ℝ => x - (a k).re) '' Set.Icc (-1 : ℝ) 1) = Set.Icc (-1 : ℝ) 1 :=
        Set.preimage_image_eq _ (Homeomorph.subRight (a k).re).injective
      have h := hpres_sub.setLIntegral_comp_preimage_emb hemb
        (fun t : ℝ => ENNReal.ofReal ((2 : ℝ) ^ S * |t| ^ (-S)))
        ((fun x : ℝ => x - (a k).re) '' Set.Icc (-1 : ℝ) 1)
      rw [hpre] at h
      exact h
    rw [hshift]
    refine lintegral_mono_set ?_
    rintro t ⟨x, ⟨hx1, hx2⟩, rfl⟩
    have hare_eq : (a k).re = (2 : ℝ) ^ (-(k + 2 : ℤ)) := Complex.ofReal_re _
    have hare0 : 0 < (a k).re := hare_eq ▸ a_re_pos k
    have hare1 : (a k).re ≤ 1 / 4 := by
      rw [hare_eq, ← a_norm]
      exact a_norm_le_quarter k
    exact ⟨by linarith, by linarith⟩
  calc ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((2 / ‖z - a k‖) ^ S)
      ≤ ∫⁻ z in Complex.measurableEquivRealProd ⁻¹' box, φ z.re := hstep1
    _ = ∫⁻ p in box, φ p.1 := hstep2
    _ = (∫⁻ x in Set.Icc (-1 : ℝ) 1, φ x) * 2 := by rw [hstep3, hvol]
    _ = 2 * ∫⁻ x in Set.Icc (-1 : ℝ) 1, φ x := mul_comm _ _
    _ ≤ 2 * ∫⁻ t in Set.Icc (-2 : ℝ) 2, ENNReal.ofReal ((2 : ℝ) ^ S * |t| ^ (-S)) :=
        mul_le_mul_right hstep4 2

private lemma u_exp_integrable :
    (∫⁻ z in ball (0 : ℂ) 1, OMA.S_mo_291283.ennExp (u z)) < ⊤ := by
  set S : ℝ := 1 / (4 * Real.log 2)
  have hS0 : 0 < S := S_pos
  let C₀ : ℝ≥0∞ := ∫⁻ t in Set.Icc (-2 : ℝ) 2,
    ENNReal.ofReal ((2 : ℝ) ^ S * |t| ^ (-S))
  have hC₀_lt : C₀ < ⊤ := lintegral_abs_rpow_lt_top
  let U : ℕ → ℂ → ℝ≥0∞ := fun N z => ∑ k ∈ Finset.range N, ENNReal.ofReal (c k) * g k z
  have hu_sup : ∀ z, u z = ⨆ N : ℕ, U N z := fun z => by
    unfold u U
    exact ENNReal.tsum_eq_iSup_nat
  have hmono_U : Monotone (fun N z => OMA.S_mo_291283.ennExp (U N z)) := by
    intro m n hmn z
    exact ennExp_mono (Finset.sum_le_sum_of_subset (Finset.range_mono hmn))
  have hmeas_U : ∀ N, Measurable (fun z => OMA.S_mo_291283.ennExp (U N z)) := by
    intro N
    have hU : Measurable (U N) := by
      refine Finset.measurable_sum _ fun k _ => ?_
      exact measurable_const.mul (g_lowerSemicontinuous k).measurable
    have hexp : Measurable OMA.S_mo_291283.ennExp := by
      unfold OMA.S_mo_291283.ennExp
      exact Measurable.ite (measurableSet_singleton ⊤) measurable_const
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ENNReal.measurable_toReal))
    exact hexp.comp hU
  have hl_eq : (∫⁻ z in ball (0 : ℂ) 1, OMA.S_mo_291283.ennExp (u z)) =
      ⨆ N : ℕ, ∫⁻ z in ball (0 : ℂ) 1, OMA.S_mo_291283.ennExp (U N z) := by
    simp_rw [hu_sup, ennExp_iSup]
    exact lintegral_iSup hmeas_U hmono_U
  rw [hl_eq]
  have hbound : ∀ N : ℕ,
      ∫⁻ z in ball (0 : ℂ) 1, OMA.S_mo_291283.ennExp (U N z) ≤
        2 * C₀ + volume (ball (0 : ℂ) 1) := by
    intro N
    have hae_ne : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), ∀ k ∈ Finset.range N, z ≠ a k := by
      have hfin : volume ((Finset.range N : Set ℕ).image a) = 0 :=
        ((Finset.finite_toSet _).image a).countable.measure_zero volume
      have hne : ∀ᵐ z ∂volume, z ∉ (Finset.range N : Set ℕ).image a :=
        compl_mem_ae_iff.mpr hfin
      filter_upwards [ae_restrict_of_ae hne] with z hz k hk hzk
      exact hz ⟨k, hk, hzk.symm⟩
    have hsum_le_S : (∑ k ∈ Finset.range N, c k) ≤ S := by
      show ∑ k ∈ Finset.range N, c k ≤ 1 / (4 * Real.log 2)
      rw [← S_val]
      have hsumm : Summable c := by
        have h1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        exact h1.mul_left (1 / (8 * Real.log 2))
      exact hsumm.sum_le_tsum (Finset.range N) (fun k _ => (c_pos k).le)
    have hpw : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)),
        OMA.S_mo_291283.ennExp (U N z) ≤
          (∑ k ∈ Finset.range N, ENNReal.ofReal (c k / S) *
            ENNReal.ofReal ((2 / ‖z - a k‖) ^ S)) + 1 := by
      filter_upwards [hae_ne, ae_restrict_mem measurableSet_ball] with z hzne hzball
      have hU_eq : U N z = ENNReal.ofReal (∑ k ∈ Finset.range N, c k * (-Real.log (‖z - a k‖ / 2))) := by
        unfold U
        rw [ENNReal.ofReal_sum_of_nonneg]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hne := hzne k hk
          simp only [g, hne, ↓reduceIte]
          rw [← ENNReal.ofReal_mul (c_pos k).le]
        · intro k hk
          have hne := hzne k hk
          have hpos : 0 < ‖z - a k‖ / 2 := by
            have := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
            positivity
          have hlt : ‖z - a k‖ / 2 < 1 := by linarith [norm_sub_a_lt_two hzball k]
          have hlog : Real.log (‖z - a k‖ / 2) < 0 := Real.log_neg hpos hlt
          exact mul_nonneg (c_pos k).le (by linarith)
      rw [hU_eq]
      unfold OMA.S_mo_291283.ennExp
      simp only [ENNReal.ofReal_ne_top, ↓reduceIte]
      have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, c k * (-Real.log (‖z - a k‖ / 2)) := by
        refine Finset.sum_nonneg fun k hk => ?_
        have hne := hzne k hk
        have hpos : 0 < ‖z - a k‖ / 2 := by
          have := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
          positivity
        have hlt : ‖z - a k‖ / 2 < 1 := by linarith [norm_sub_a_lt_two hzball k]
        exact mul_nonneg (c_pos k).le (by linarith [Real.log_neg hpos hlt])
      rw [ENNReal.toReal_ofReal hsum_nonneg]
      let w0 : ℝ := 1 - (∑ k ∈ Finset.range N, c k / S)
      have hw0 : 0 ≤ w0 := by
        show 0 ≤ 1 - ∑ k ∈ Finset.range N, c k / S
        rw [← Finset.sum_div]
        have : (∑ k ∈ Finset.range N, c k) / S ≤ 1 := (div_le_one hS0).mpr hsum_le_S
        linarith
      have hconv : Real.exp (∑ k ∈ Finset.range N, c k * (-Real.log (‖z - a k‖ / 2))) ≤
          (∑ k ∈ Finset.range N, (c k / S) * (2 / ‖z - a k‖) ^ S) + w0 := by
        let w : ℕ → ℝ := fun k => if k < N then c k / S else w0
        let x : ℕ → ℝ := fun k => if k < N then S * (-Real.log (‖z - a k‖ / 2)) else 0
        have hw_nonneg : ∀ k ∈ Finset.range (N + 1), 0 ≤ w k := by
          intro k _
          by_cases hk : k < N
          · simp only [w, hk, ↓reduceIte]; exact div_nonneg (c_pos k).le hS0.le
          · simp only [w, hk, ↓reduceIte]; exact hw0
        have hw_sum : ∑ k ∈ Finset.range (N + 1), w k = 1 := by
          rw [Finset.sum_range_succ]
          have hlt : ∑ k ∈ Finset.range N, w k = ∑ k ∈ Finset.range N, c k / S :=
            Finset.sum_congr rfl fun k hk => by simp [w, Finset.mem_range.mp hk]
          rw [hlt]
          simp [w, w0]
        have hwx : ∑ k ∈ Finset.range (N + 1), w k • x k =
            ∑ k ∈ Finset.range N, c k * (-Real.log (‖z - a k‖ / 2)) := by
          rw [Finset.sum_range_succ]
          have hN : w N • x N = 0 := by simp [x]
          rw [hN, add_zero]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k < N := Finset.mem_range.mp hk
          simp only [w, x, hkn, ↓reduceIte, smul_eq_mul]
          field_simp [hS0.ne']
        have hjensen := convexOn_exp.map_sum_le (p := x) hw_nonneg hw_sum (fun _ _ => Set.mem_univ _)
        rw [hwx] at hjensen
        refine le_trans hjensen ?_
        rw [Finset.sum_range_succ]
        have hN : w N • Real.exp (x N) = w0 := by simp [w, x]
        rw [hN]
        gcongr with k hk
        refine le_of_eq ?_
        have hkn : k < N := Finset.mem_range.mp hk
        simp only [w, x, hkn, ↓reduceIte, smul_eq_mul]
        congr 1
        have hne := hzne k hk
        have hpos : 0 < ‖z - a k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have harg : -Real.log (‖z - a k‖ / 2) = Real.log (2 / ‖z - a k‖) := by
          rw [Real.log_div hpos.ne' (by norm_num), Real.log_div (by norm_num) hpos.ne']
          ring
        rw [harg, Real.rpow_def_of_pos (by positivity), mul_comm]
      have hw0_le1 : w0 ≤ 1 := by
        show 1 - ∑ k ∈ Finset.range N, c k / S ≤ 1
        have : 0 ≤ ∑ k ∈ Finset.range N, c k / S :=
          Finset.sum_nonneg fun k _ => div_nonneg (c_pos k).le hS0.le
        linarith
      have hterm_nonneg : ∀ k ∈ Finset.range N, 0 ≤ (c k / S) * (2 / ‖z - a k‖) ^ S := fun k _ =>
        mul_nonneg (div_nonneg (c_pos k).le hS0.le) (Real.rpow_nonneg (by positivity) S)
      calc ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range N, c k * (-Real.log (‖z - a k‖ / 2))))
          ≤ ENNReal.ofReal ((∑ k ∈ Finset.range N, (c k / S) * (2 / ‖z - a k‖) ^ S) + 1) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal (∑ k ∈ Finset.range N, (c k / S) * (2 / ‖z - a k‖) ^ S) + 1 := by
            rw [ENNReal.ofReal_add (Finset.sum_nonneg hterm_nonneg) zero_le_one,
              ENNReal.ofReal_one]
        _ = (∑ k ∈ Finset.range N, ENNReal.ofReal (c k / S) *
              ENNReal.ofReal ((2 / ‖z - a k‖) ^ S)) + 1 := by
            congr 1
            rw [ENNReal.ofReal_sum_of_nonneg hterm_nonneg]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [ENNReal.ofReal_mul (div_nonneg (c_pos k).le hS0.le)]
    calc ∫⁻ z in ball (0 : ℂ) 1, OMA.S_mo_291283.ennExp (U N z)
        ≤ ∫⁻ z in ball (0 : ℂ) 1,
            ((∑ k ∈ Finset.range N, ENNReal.ofReal (c k / S) *
              ENNReal.ofReal ((2 / ‖z - a k‖) ^ S)) + 1) :=
          lintegral_mono_ae hpw
      _ = (∫⁻ z in ball (0 : ℂ) 1,
            ∑ k ∈ Finset.range N, ENNReal.ofReal (c k / S) *
              ENNReal.ofReal ((2 / ‖z - a k‖) ^ S)) + volume (ball (0 : ℂ) 1) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, one_mul,
            Measure.restrict_apply_univ]
      _ = (∑ k ∈ Finset.range N, ENNReal.ofReal (c k / S) *
            ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((2 / ‖z - a k‖) ^ S)) +
            volume (ball (0 : ℂ) 1) := by
          congr 1
          have hmeas_term : ∀ k ∈ Finset.range N,
              Measurable (fun z : ℂ => ENNReal.ofReal (c k / S) * ENNReal.ofReal ((2 / ‖z - a k‖) ^ S)) := by
            intro k _
            exact measurable_const.mul (ENNReal.measurable_ofReal.comp
              ((measurable_const.div (continuous_norm.comp
                (continuous_id.sub continuous_const)).measurable).pow_const S))
          rw [lintegral_finsetSum (Finset.range N) hmeas_term]
          refine Finset.sum_congr rfl fun k _ => ?_
          exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            ((measurable_const.div (continuous_norm.comp
              (continuous_id.sub continuous_const)).measurable).pow_const S))
      _ ≤ (∑ k ∈ Finset.range N, ENNReal.ofReal (c k / S) * (2 * C₀)) +
            volume (ball (0 : ℂ) 1) := by
          gcongr with k _
          exact lintegral_inv_norm_rpow_le k
      _ = (∑ k ∈ Finset.range N, ENNReal.ofReal (c k / S)) * (2 * C₀) +
            volume (ball (0 : ℂ) 1) := by
          rw [Finset.sum_mul]
      _ ≤ 1 * (2 * C₀) + volume (ball (0 : ℂ) 1) := by
          gcongr
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => div_nonneg (c_pos k).le hS0.le),
            ← Finset.sum_div, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ((div_le_one hS0).mpr hsum_le_S)
      _ = 2 * C₀ + volume (ball (0 : ℂ) 1) := by rw [one_mul]
  refine lt_of_le_of_lt (iSup_le hbound) ?_
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hC₀_lt, measure_ball_lt_top⟩

end OMA.P_mo_291283

theorem OMA.solution : type_of% @OMA.S_mo_291283.main := by
  refine ⟨OMA.P_mo_291283.u,
    fun z hz => OMA.P_mo_291283.u_pos hz,
    OMA.P_mo_291283.u_lowerSemicontinuous.lowerSemicontinuousOn _,
    OMA.P_mo_291283.u_superMeanValue,
    OMA.P_mo_291283.u_zero,
    OMA.P_mo_291283.u_exp_integrable, ?_⟩
  intro r hr
  have htend : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmem : Set.Iio (4 * r) ∈ nhds (0 : ℝ) := isOpen_Iio.mem_nhds (by show (0 : ℝ) < 4 * r; linarith)
  rcases (htend.eventually hmem).exists with ⟨k, hk⟩
  refine ⟨OMA.P_mo_291283.a k, ?_, ?_⟩
  · simp only [mem_ball, dist_zero_right, OMA.P_mo_291283.a_norm]
    have hpow : (2 : ℝ) ^ (-(k + 2 : ℤ)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
      have h1 : (-(k + 2 : ℤ)) = -(k : ℤ) - 2 := by omega
      rw [h1, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast]
      simp [one_div]
      ring
    rw [hpow]
    linarith [hk]
  · rw [eq_top_iff]
    calc (⊤ : ℝ≥0∞) = ENNReal.ofReal (OMA.P_mo_291283.c k) * ⊤ :=
          (ENNReal.mul_top (ENNReal.ofReal_pos.mpr (OMA.P_mo_291283.c_pos k)).ne').symm
      _ = ENNReal.ofReal (OMA.P_mo_291283.c k) * OMA.P_mo_291283.g k (OMA.P_mo_291283.a k) := by
          simp [OMA.P_mo_291283.g]
      _ ≤ OMA.P_mo_291283.u (OMA.P_mo_291283.a k) := ENNReal.le_tsum k
