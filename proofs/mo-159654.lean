import OMAStatements.S_mo_159654

/-!
# Proof of MathOverflow 159654

We expand `log (x + a) = log (a + 1) + log (1 - (1 - x) / (a + 1))` on `(0, 1)` into the
convergent power series `- ∑' n, ((1 - x) / (a + 1))^(n + 1) / (n + 1)`, apply dominated
convergence with respect to the probability measure `betaMeasure α β`, and evaluate each
moment `∫ x, (1 - x)^(n + 1) ∂(betaMeasure α β) = beta α (β + n + 1) / beta α β`.
-/

namespace OMA.P_mo_159654

open MeasureTheory ProbabilityTheory Filter Topology

section Helpers

private lemma tendsto_log_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, r ^ (k + 1) / ((k : ℝ) + 1))
      atTop (nhds (-Real.log (1 - r))) := by
  have hint_log : ∫ t in (0 : ℝ)..r, (1 - t)⁻¹ = -Real.log (1 - r) := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r,
        HasDerivAt (fun x : ℝ => -Real.log (1 - x)) (1 - t)⁻¹ t := by
      intro t ht
      rw [Set.uIcc_of_le hr0, Set.mem_Icc] at ht
      have h1t : 1 - t ≠ 0 := by linarith
      have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        change HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) t at h
        rwa [zero_sub] at h
      have hlog := (hlin.log h1t).neg
      have hval : -(-1 / (1 - t)) = (1 - t)⁻¹ := by
        field_simp [h1t]
      rwa [hval] at hlog
    have hcont : ContinuousOn (fun t : ℝ => (1 - t)⁻¹) (Set.uIcc (0 : ℝ) r) := by
      refine (continuousOn_const.sub continuousOn_id).inv₀ fun t ht => ?_
      dsimp
      rw [Set.uIcc_of_le hr0, Set.mem_Icc] at ht
      linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp
  have hint_pow : ∀ N : ℕ,
      ∫ t in (0 : ℝ)..r, (∑ k ∈ Finset.range N, t ^ k) =
        ∑ k ∈ Finset.range N, r ^ (k + 1) / ((k : ℝ) + 1) := by
    intro N
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [integral_pow]
    · intro k _
      exact (continuous_pow k).intervalIntegrable 0 r
  have hbound : ∀ N : ℕ,
      ‖(-Real.log (1 - r)) - ∑ k ∈ Finset.range N, r ^ (k + 1) / ((k : ℝ) + 1)‖ ≤
        r ^ N / (1 - r) * r := by
    intro N
    rw [← hint_log, ← hint_pow N]
    have hcont1 : ContinuousOn (fun t : ℝ => (1 - t)⁻¹) (Set.uIcc (0 : ℝ) r) := by
      refine (continuousOn_const.sub continuousOn_id).inv₀ fun t ht => ?_
      dsimp
      rw [Set.uIcc_of_le hr0, Set.mem_Icc] at ht
      linarith
    have hcont2 : ContinuousOn (fun t : ℝ => ∑ k ∈ Finset.range N, t ^ k) (Set.uIcc (0 : ℝ) r) :=
      Continuous.continuousOn (continuous_finsetSum _ fun k _ => continuous_pow k)
    rw [← intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable]
    have hdiff : ∀ t ∈ Set.uIcc (0 : ℝ) r,
        (1 - t)⁻¹ - ∑ k ∈ Finset.range N, t ^ k = t ^ N / (1 - t) := by
      intro t ht
      rw [Set.uIcc_of_le hr0, Set.mem_Icc] at ht
      have h1t : 1 - t ≠ 0 := by linarith
      have ht1 : t ≠ 1 := by linarith
      rw [geom_sum_eq ht1]
      have ht1' : t - 1 ≠ 0 := by linarith
      field_simp [h1t, ht1']
      ring
    rw [intervalIntegral.integral_congr hdiff]
    have hconst : ∀ t ∈ Set.uIoc (0 : ℝ) r, ‖t ^ N / (1 - t)‖ ≤ r ^ N / (1 - r) := by
      intro t ht
      rw [Set.uIoc_of_le hr0, Set.mem_Ioc] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have h1t : 0 < 1 - t := by linarith
      have h1r : 0 < 1 - r := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg ht0 N) h1t.le)]
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht0 ht.2 N) h1t.le).trans
        (div_le_div_of_nonneg_left (pow_nonneg hr0 N) h1r (by linarith))
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hconst
    simpa [abs_of_nonneg hr0] using hle
  have htend0 : Tendsto (fun N : ℕ => r ^ N / (1 - r) * r) atTop (nhds 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).div_const (1 - r)).mul_const r)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) htend0
  have hrev := hbound N
  rwa [norm_sub_rev] at hrev

private lemma measurable_betaPDF (α β : ℝ) : Measurable (betaPDF α β) := by
  have hreal : Measurable (betaPDFReal α β) := by
    have hfun : betaPDFReal α β = fun x : ℝ =>
        if x ∈ Set.Ioo (0 : ℝ) 1 then
          1 / beta α β * x ^ (α - 1) * (1 - x) ^ (β - 1)
        else 0 := by
      ext x
      simp [betaPDFReal, Set.mem_Ioo]
    rw [hfun]
    refine Measurable.ite measurableSet_Ioo ?_ measurable_const
    exact ((measurable_const (a := 1 / beta α β)).mul
      ((measurable_id : Measurable fun x : ℝ => x).pow_const (α - 1))).mul
      (((measurable_const (a := (1 : ℝ)).sub
        (measurable_id : Measurable fun x : ℝ => x)).pow_const (β - 1)))
  exact hreal.ennreal_ofReal

private lemma beta_pos_of_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : 0 < beta α β := by
  by_contra hle
  have hle0 : beta α β ≤ 0 := not_lt.mp hle
  have hzero : ∀ x : ℝ, betaPDF α β x = 0 := by
    intro x
    simp only [betaPDF, betaPDFReal]
    split_ifs with hx
    · have hx0 : 0 ≤ x ^ (α - 1) := Real.rpow_nonneg hx.1.le _
      have hx1 : 0 ≤ (1 - x) ^ (β - 1) := Real.rpow_nonneg (by linarith [hx.2]) _
      have hdiv : 1 / beta α β ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hle0
      have hprod : 1 / beta α β * x ^ (α - 1) * (1 - x) ^ (β - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hdiv hx0) hx1
      exact ENNReal.ofReal_of_nonpos hprod
    · simp
  have h1 : (∫⁻ x : ℝ, betaPDF α β x) = 1 := lintegral_betaPDF_eq_one hα hβ
  simp [hzero] at h1

private lemma betaMeasure_univ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaMeasure α β Set.univ = 1 := by
  rw [betaMeasure, withDensity_apply (betaPDF α β) MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_betaPDF_eq_one hα hβ

private lemma ae_mem_Ioo_betaMeasure {α β : ℝ} :
    ∀ᵐ x ∂(betaMeasure α β), x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff, show {a : ℝ | a ∉ Set.Ioo (0 : ℝ) 1} = (Set.Ioo (0 : ℝ) 1)ᶜ from rfl,
    betaMeasure, withDensity_apply (betaPDF α β) measurableSet_Ioo.compl]
  have hzero : Set.EqOn (betaPDF α β) 0 (Set.Ioo (0 : ℝ) 1)ᶜ := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Ioo] at hx
    simp [betaPDF, betaPDFReal, hx]
  rw [setLIntegral_congr_fun measurableSet_Ioo.compl hzero]
  simp

private lemma betaMeasure_moment_one_sub {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    ∫ x, (1 - x) ^ (n + 1) ∂(betaMeasure α β) = beta α (β + (n : ℝ) + 1) / beta α β := by
  have hnonneg : 0 ≤ᵐ[betaMeasure α β] fun x : ℝ => (1 - x) ^ (n + 1) := by
    filter_upwards [ae_mem_Ioo_betaMeasure (α := α) (β := β)] with x hx
    exact pow_nonneg (by linarith [hx.2]) _
  have hcont_pow : Continuous (fun x : ℝ => (1 - x) ^ (n + 1)) := by fun_prop
  have hae : AEStronglyMeasurable (fun x : ℝ => (1 - x) ^ (n + 1)) (betaMeasure α β) :=
    hcont_pow.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hae, betaMeasure]
  rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_betaPDF α β)
    hcont_pow.measurable.ennreal_ofReal]
  have hbeta0 : 0 < beta α β := beta_pos_of_pos hα hβ
  have hbeta1 : 0 < beta α (β + (n : ℝ) + 1) := beta_pos_of_pos hα (by positivity)
  have hfun : (fun x : ℝ => betaPDF α β x * ENNReal.ofReal ((1 - x) ^ (n + 1))) =
      fun x : ℝ => ENNReal.ofReal (beta α (β + (n : ℝ) + 1) / beta α β) *
        betaPDF α (β + (n : ℝ) + 1) x := by
    ext x
    by_cases hx : 0 < x ∧ x < 1
    · have h1x : 0 < 1 - x := by linarith [hx.2]
      have hx_nonneg : 0 ≤ betaPDFReal α β x := by
        simp only [betaPDFReal, if_pos hx]
        exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one hbeta0.le) (Real.rpow_nonneg hx.1.le _))
          (Real.rpow_nonneg h1x.le _)
      have hpow_nonneg : 0 ≤ (1 - x) ^ (n + 1) := pow_nonneg h1x.le _
      have hrat_nonneg : 0 ≤ beta α (β + (n : ℝ) + 1) / beta α β := div_nonneg hbeta1.le hbeta0.le
      have h2_nonneg : 0 ≤ betaPDFReal α (β + (n : ℝ) + 1) x := by
        simp only [betaPDFReal, if_pos hx]
        exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one hbeta1.le) (Real.rpow_nonneg hx.1.le _))
          (Real.rpow_nonneg h1x.le _)
      rw [betaPDF, betaPDF, ← ENNReal.ofReal_mul hx_nonneg, ← ENNReal.ofReal_mul hrat_nonneg]
      congr 1
      simp only [betaPDFReal, if_pos hx]
      have hrpow : (1 - x) ^ (β - 1) * (1 - x) ^ (n + 1) =
          (1 - x) ^ (β + (n : ℝ) + 1 - 1) := by
        rw [← Real.rpow_natCast (1 - x) (n + 1), ← Real.rpow_add h1x]
        congr 1
        push_cast
        ring
      calc
        1 / beta α β * x ^ (α - 1) * (1 - x) ^ (β - 1) * (1 - x) ^ (n + 1)
          = (1 / beta α β) * x ^ (α - 1) * ((1 - x) ^ (β - 1) * (1 - x) ^ (n + 1)) := by ring
        _ = (1 / beta α β) * x ^ (α - 1) * (1 - x) ^ (β + (n : ℝ) + 1 - 1) := by rw [hrpow]
        _ = beta α (β + (n : ℝ) + 1) / beta α β *
              (1 / beta α (β + (n : ℝ) + 1) * x ^ (α - 1) *
                (1 - x) ^ (β + (n : ℝ) + 1 - 1)) := by
              field_simp [hbeta0.ne', hbeta1.ne']
    · simp [betaPDF, betaPDFReal, hx]
  simp only [Pi.mul_apply]
  rw [hfun, lintegral_const_mul _ (measurable_betaPDF α (β + (n : ℝ) + 1))]
  rw [lintegral_betaPDF_eq_one hα (by positivity : 0 < β + (n : ℝ) + 1), mul_one]
  exact ENNReal.toReal_ofReal (div_nonneg hbeta1.le hbeta0.le)

end Helpers

end OMA.P_mo_159654

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_159654 OMA.P_mo_159654

/-- Proof of `OMA.S_mo_159654.main`: logarithmic moment expansion of `betaMeasure α β`. -/
theorem OMA.solution : type_of% @OMA.S_mo_159654.main := by
  intro α β a hα hβ ha
  let μ : Measure ℝ := betaMeasure α β
  have hμ_univ : μ Set.univ = 1 := betaMeasure_univ hα hβ
  have hμ_lt_top : μ Set.univ < ⊤ := by rw [hμ_univ]; exact ENNReal.one_lt_top
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 := ae_mem_Ioo_betaMeasure
  let F : ℕ → ℝ → ℝ := fun N x =>
    ∑ n ∈ Finset.range N, (1 - x) ^ (n + 1) / ((n : ℝ) + 1) * (1 / (a + 1)) ^ (n + 1)
  have hF_meas : ∀ N : ℕ, AEStronglyMeasurable (F N) μ := by
    intro N
    have hcont : Continuous (F N) :=
      continuous_finsetSum _ fun n _ =>
        (((continuous_const.sub continuous_id).pow (n + 1)).div_const _).mul continuous_const
    exact hcont.aestronglyMeasurable
  have hbound_int : Integrable (fun _ : ℝ => 1 / a) μ :=
    integrable_const_iff.mpr (Or.inr ⟨hμ_lt_top⟩)
  have hF_bound : ∀ N : ℕ, ∀ᵐ x ∂μ, ‖F N x‖ ≤ 1 / a := by
    intro N
    filter_upwards [hae] with x hx
    have h1x0 : 0 ≤ 1 - x := by linarith [hx.2]
    have h1x1 : 1 - x ≤ 1 := by linarith [hx.1]
    have ha1 : 0 < a + 1 := by linarith
    have hFN_nonneg : 0 ≤ F N x := by
      refine Finset.sum_nonneg fun n _ => ?_
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hFN_nonneg]
    calc
      ∑ n ∈ Finset.range N, (1 - x) ^ (n + 1) / ((n : ℝ) + 1) * (1 / (a + 1)) ^ (n + 1)
        ≤ ∑ n ∈ Finset.range N, (1 / (a + 1)) ^ (n + 1) := by
            refine Finset.sum_le_sum fun n _ => ?_
            have hpow_le : (1 - x) ^ (n + 1) ≤ 1 := pow_le_one₀ h1x0 h1x1
            have hdiv_le : (1 - x) ^ (n + 1) / ((n : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
              exact hpow_le.trans (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
            exact mul_le_of_le_one_left (by positivity) hdiv_le
      _ = (1 / (a + 1)) * ∑ n ∈ Finset.range N, (1 / (a + 1)) ^ n := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ (1 / (a + 1)) * (1 / (1 - 1 / (a + 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hne : 1 / (a + 1) ≠ 1 := by
              intro heq
              have := (div_eq_one_iff_eq ha1.ne').mp heq
              linarith
            rw [geom_sum_eq hne]
            have h1sub : 1 - 1 / (a + 1) = a / (a + 1) := by field_simp [ha1.ne']; ring
            have hrew : ((1 / (a + 1)) ^ N - 1) / (1 / (a + 1) - 1) =
                (1 - (1 / (a + 1)) ^ N) / (1 - 1 / (a + 1)) := by
              have hne1 : 1 / (a + 1) - 1 ≠ 0 := sub_ne_zero.mpr hne
              have hne2 : 1 - 1 / (a + 1) ≠ 0 := by rw [h1sub]; positivity
              field_simp [hne1, hne2]
              ring
            rw [hrew]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : 0 ≤ 1 / (a + 1)) N])
              (by rw [h1sub]; positivity)
      _ = 1 / a := by
            field_simp [ha.ne', ha1.ne']
            ring
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => F N x) atTop
      (nhds (Real.log (a + 1) - Real.log (x + a))) := by
    filter_upwards [hae] with x hx
    have ha1 : 0 < a + 1 := by linarith
    have hxa : 0 < x + a := by linarith [hx.1]
    set r : ℝ := (1 - x) / (a + 1)
    have hr0 : 0 ≤ r := div_nonneg (by linarith [hx.2]) ha1.le
    have hr1 : r < 1 := (div_lt_one ha1).mpr (by linarith [hx.1])
    have hlog_eq : -Real.log (1 - r) = Real.log (a + 1) - Real.log (x + a) := by
      have h1r : 1 - r = (x + a) / (a + 1) := by
        dsimp [r]
        field_simp [ha1.ne']
        ring
      rw [h1r, Real.log_div hxa.ne' ha1.ne']
      ring
    rw [← hlog_eq]
    have hF_eq : (fun N : ℕ => F N x) =
        fun N : ℕ => ∑ n ∈ Finset.range N, r ^ (n + 1) / ((n : ℝ) + 1) := by
      ext N
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [r]
      calc
        (1 - x) ^ (n + 1) / ((n : ℝ) + 1) * (1 / (a + 1)) ^ (n + 1)
          = ((1 - x) * (1 / (a + 1))) ^ (n + 1) / ((n : ℝ) + 1) := by rw [mul_pow]; ring
        _ = ((1 - x) / (a + 1)) ^ (n + 1) / ((n : ℝ) + 1) := by rw [mul_one_div]
    rw [hF_eq]
    exact tendsto_log_one_sub hr0 hr1
  have htend_int : Tendsto (fun N : ℕ => ∫ x, F N x ∂μ) atTop
      (nhds (∫ x, (Real.log (a + 1) - Real.log (x + a)) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1 / a) hF_meas hbound_int hF_bound hF_lim
  have hint_log : Integrable (fun x : ℝ => Real.log (x + a)) μ := by
    let C : ℝ := max |Real.log a| |Real.log (a + 1)|
    refine (integrable_const_iff.mpr (Or.inr ⟨hμ_lt_top⟩) : Integrable (fun _ : ℝ => C) μ).mono' ?_ ?_
    · exact (Real.measurable_log.comp (measurable_id.add_const a)).aestronglyMeasurable
    · filter_upwards [hae] with x hx
      have hxa : a ≤ x + a := by linarith [hx.1]
      have hxa1 : x + a ≤ a + 1 := by linarith [hx.2]
      have hlog_lo : Real.log a ≤ Real.log (x + a) := Real.log_le_log ha hxa
      have hlog_hi : Real.log (x + a) ≤ Real.log (a + 1) := Real.log_le_log (by linarith) hxa1
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log a), le_max_left |Real.log a| |Real.log (a + 1)|],
        by linarith [le_abs_self (Real.log (a + 1)), le_max_right |Real.log a| |Real.log (a + 1)|]⟩
  have hint_const : Integrable (fun _ : ℝ => Real.log (a + 1)) μ :=
    integrable_const_iff.mpr (Or.inr ⟨hμ_lt_top⟩)
  have hrhs_int : ∫ x, (Real.log (a + 1) - Real.log (x + a)) ∂μ =
      Real.log (a + 1) - ∫ x, Real.log (x + a) ∂μ := by
    rw [integral_sub hint_const hint_log, integral_const]
    simp [Measure.real, hμ_univ]
  have hlhs_int : ∀ N : ℕ, ∫ x, F N x ∂μ =
      ∑ n ∈ Finset.range N,
        beta α (β + (n : ℝ) + 1) / beta α β / ((n : ℝ) + 1) * (1 / (a + 1)) ^ (n + 1) := by
    intro N
    have hint_term : ∀ n : ℕ,
        Integrable (fun x : ℝ => (1 - x) ^ (n + 1) / ((n : ℝ) + 1) * (1 / (a + 1)) ^ (n + 1)) μ := by
      intro n
      refine (integrable_const_iff.mpr (Or.inr ⟨hμ_lt_top⟩) : Integrable (fun _ : ℝ => 1 / a) μ).mono'
        ?_ ?_
      · exact (((Continuous.pow (continuous_const.sub continuous_id) _).div_const _).mul
          continuous_const).aestronglyMeasurable
      · filter_upwards [hae] with x hx
        have h1x0 : 0 ≤ 1 - x := by linarith [hx.2]
        have h1x1 : 1 - x ≤ 1 := by linarith [hx.1]
        have ha1 : 0 < a + 1 := by linarith
        have hpow_le : (1 - x) ^ (n + 1) ≤ 1 := pow_le_one₀ h1x0 h1x1
        have hdiv_le : (1 - x) ^ (n + 1) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          exact hpow_le.trans (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
        have hterm_nn : 0 ≤ (1 - x) ^ (n + 1) / ((n : ℝ) + 1) * (1 / (a + 1)) ^ (n + 1) := by
          positivity
        have hpow_a : (1 / (a + 1)) ^ (n + 1) ≤ 1 / a := by
          have h1 : 1 / (a + 1) ≤ 1 := (div_le_one ha1).mpr (by linarith)
          have h2 : (1 / (a + 1)) ^ (n + 1) ≤ 1 / (a + 1) := by
            simpa using pow_le_pow_of_le_one (by positivity) h1 (Nat.succ_pos n)
          exact h2.trans (div_le_div_of_nonneg_left zero_le_one ha (by linarith))
        rw [Real.norm_eq_abs, abs_of_nonneg hterm_nn]
        exact (mul_le_of_le_one_left (by positivity) hdiv_le).trans hpow_a
    dsimp [F]
    rw [integral_finsetSum _ fun n _ => hint_term n]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_mul_const, integral_div, betaMeasure_moment_one_sub hα hβ n]
  rw [hrhs_int] at htend_int
  have htend_series : Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N,
        beta α (β + (n : ℝ) + 1) / beta α β / ((n : ℝ) + 1) * (1 / (a + 1)) ^ (n + 1))
      atTop (nhds (Real.log (a + 1) - ∫ x, Real.log (x + a) ∂μ)) := by
    simpa [hlhs_int] using htend_int
  have hterm_nn : ∀ n : ℕ,
      0 ≤ beta α (β + (n : ℝ) + 1) / beta α β / ((n : ℝ) + 1) * (1 / (a + 1)) ^ (n + 1) := by
    intro n
    have hb0 := (beta_pos_of_pos hα hβ).le
    have hb1 := (beta_pos_of_pos hα (by positivity : 0 < β + (n : ℝ) + 1)).le
    positivity
  have hhasSum : HasSum
      (fun n : ℕ => beta α (β + (n : ℝ) + 1) / beta α β / ((n : ℝ) + 1) * (1 / (a + 1)) ^ (n + 1))
      (Real.log (a + 1) - ∫ x, Real.log (x + a) ∂μ) :=
    (hasSum_iff_tendsto_nat_of_nonneg hterm_nn _).mpr htend_series
  linarith [hhasSum.tsum_eq]
