import OMAStatements.S_arxiv_2509_17590
import Mathlib

open MeasureTheory Set Filter Topology

private theorem gauss_half (s : ℝ) (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), 2 * t * Real.exp (-(1 / (2 * s)) * t ^ 2) = 2 * s := by
  have hb : 0 < 1 / (2 * s) := by positivity
  have hint : IntegrableOn (fun t : ℝ => 2 * t * Real.exp (-(1 / (2 * s)) * t ^ 2)) (Ioi 0) := by
    have := (integrable_mul_exp_neg_mul_sq hb).const_mul 2
    refine (this.integrableOn).congr_fun (fun t _ => by ring) measurableSet_Ioi
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -(2 * s) * Real.exp (-(1 / (2 * s)) * t ^ 2))
      (2 * x * Real.exp (-(1 / (2 * s)) * x ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(1 / (2 * s)) * t ^ 2) (-(1 / (2 * s)) * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-(1 / (2 * s)))
    have h2 := (h1.exp).const_mul (-(2 * s))
    refine h2.congr_deriv ?_
    field_simp
  have hlim : Tendsto (fun t : ℝ => -(2 * s) * Real.exp (-(1 / (2 * s)) * t ^ 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => Real.exp (-(1 / (2 * s)) * t ^ 2)) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      apply Tendsto.const_mul_atTop_of_neg (by linarith)
      exact tendsto_pow_atTop (by norm_num)
    simpa using h0.const_mul (-(2 * s))
  have hc : ContinuousWithinAt (fun t : ℝ => -(2 * s) * Real.exp (-(1 / (2 * s)) * t ^ 2)) (Ici 0) 0 := by
    apply Continuous.continuousWithinAt
    fun_prop
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hderiv hint hlim]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_17590.main := by
  intro Ω _ P _ X σ hX hσ hmgf a ha
  set s := σ ^ 2 with hs_def
  have hs : 0 < s := hσ
  set f : Ω → ℝ := fun ω => max (X ω - a) 0 with hf_def
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω => le_max_right _ _
  have key : ∀ ω, ENNReal.ofReal ((max (X ω - a) 0) ^ 2) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..f ω, 2 * t) := by
    intro ω
    congr 1
    rw [intervalIntegral.integral_const_mul, integral_id]
    simp [hf_def]
    ring
  rw [lintegral_congr key]
  have hfm : Measurable f := (hX.sub_const a).max measurable_const
  have hgc : Continuous (fun t : ℝ => 2 * t) := by fun_prop
  rw [lintegral_comp_eq_lintegral_meas_lt_mul (g := fun t : ℝ => 2 * t) P
    (Filter.Eventually.of_forall hf_nn) hfm.aemeasurable
    (fun t _ => hgc.intervalIntegrable _ _)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => by
      have : (0 : ℝ) < t := ht
      positivity))]
  have hbound : ∀ t ∈ Ioi (0 : ℝ), P {ω | t < f ω} * ENNReal.ofReal (2 * t) ≤
      ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * s))) * (2 * t * Real.exp (-(1 / (2 * s)) * t ^ 2))) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    set l := (a + t) / s with hl
    have hl0 : 0 < l := by positivity
    set c := Real.exp (l * (a + t)) with hc
    have hsub : {ω | t < f ω} ⊆ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (Real.exp (l * X ω))} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have : a + t < X ω := by
        rcases le_total (X ω - a) 0 with h | h
        · rw [hf_def] at hω
          simp only [max_eq_right h] at hω
          linarith
        · rw [hf_def] at hω
          simp only [max_eq_left h] at hω
          linarith
      nlinarith
    have hmarkov := mul_meas_ge_le_lintegral₀
      (μ := P) (f := fun ω => ENNReal.ofReal (Real.exp (l * X ω)))
      ((hX.const_mul l).exp.ennreal_ofReal.aemeasurable) (ENNReal.ofReal c)
    have h1 : ENNReal.ofReal c * P {ω | t < f ω} ≤ ENNReal.ofReal (Real.exp (l ^ 2 * σ ^ 2 / 2)) :=
      ((mul_le_mul_right (measure_mono hsub) _).trans hmarkov).trans (hmgf l hl0)
    have hcpos : 0 < c := Real.exp_pos _
    have h2 : P {ω | t < f ω} ≤ ENNReal.ofReal (Real.exp (-((a + t) ^ 2 / (2 * s)))) := by
      have hc' : ENNReal.ofReal c ≠ 0 := by simpa using hcpos
      have hc'' : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
      calc P {ω | t < f ω} = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * P {ω | t < f ω}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc' hc'', one_mul]
        _ ≤ (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (Real.exp (l ^ 2 * σ ^ 2 / 2)) :=
            mul_le_mul_right h1 _
        _ = ENNReal.ofReal (c⁻¹ * Real.exp (l ^ 2 * σ ^ 2 / 2)) := by
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr hcpos.le), ENNReal.ofReal_inv_of_pos hcpos]
        _ = ENNReal.ofReal (Real.exp (-((a + t) ^ 2 / (2 * s)))) := by
            congr 1
            rw [hc, ← Real.exp_neg, ← Real.exp_add]
            congr 1
            rw [hl, ← hs_def]
            field_simp
            ring
    calc P {ω | t < f ω} * ENNReal.ofReal (2 * t)
        ≤ ENNReal.ofReal (Real.exp (-((a + t) ^ 2 / (2 * s)))) * ENNReal.ofReal (2 * t) :=
          mul_le_mul_left h2 _
      _ = ENNReal.ofReal (Real.exp (-((a + t) ^ 2 / (2 * s))) * (2 * t)) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hexp : Real.exp (-((a + t) ^ 2 / (2 * s))) ≤
              Real.exp (-(a ^ 2 / (2 * s))) * Real.exp (-(1 / (2 * s)) * t ^ 2) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have h3 : a ^ 2 / (2 * s) + 1 / (2 * s) * t ^ 2 ≤ (a + t) ^ 2 / (2 * s) := by
              have : a ^ 2 / (2 * s) + 1 / (2 * s) * t ^ 2 = (a ^ 2 + t ^ 2) / (2 * s) := by ring
              rw [this]
              apply div_le_div_of_nonneg_right _ (by positivity)
              nlinarith
            linarith
          nlinarith [Real.exp_pos (-(a ^ 2 / (2 * s))), Real.exp_pos (-(1 / (2 * s)) * t ^ 2)]
  calc ∫⁻ t in Ioi 0, P {ω | t < f ω} * ENNReal.ofReal (2 * t)
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal
          (Real.exp (-(a ^ 2 / (2 * s))) * (2 * t * Real.exp (-(1 / (2 * s)) * t ^ 2))) :=
        setLIntegral_mono' measurableSet_Ioi hbound
    _ = ENNReal.ofReal (∫ t in Ioi 0,
          Real.exp (-(a ^ 2 / (2 * s))) * (2 * t * Real.exp (-(1 / (2 * s)) * t ^ 2))) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · have hb : 0 < 1 / (2 * s) := by positivity
          have := ((integrable_mul_exp_neg_mul_sq hb).const_mul
            (2 * Real.exp (-(a ^ 2 / (2 * s))))).integrableOn (s := Ioi 0)
          refine this.congr_fun (fun t _ => by ring) measurableSet_Ioi
        · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
          have : (0 : ℝ) < t := ht
          positivity
    _ = ENNReal.ofReal (2 * σ ^ 2 * Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) := by
        congr 1
        rw [integral_const_mul, gauss_half s hs, hs_def]
        ring
