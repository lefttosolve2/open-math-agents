import OMAStatements.S_mo_184377
import Mathlib

/-!
In dimension one with A = Z = W = 1, the measurement h updates the covariance
p to 1 + p/(1 + p h²). A standard Gaussian marginal for every measurement
does not specify a joint distribution through time.

First draw one standard Gaussian h and reuse it at every step. Almost surely the
covariances converge to (1 + sqrt(1 + 4/h²))/2. This limit has infinite mean,
and the means of the finite iterates tend to infinity. Next draw a fresh
independent standard Gaussian at every step. Pushing the product law through
the same update gives finite means uniformly bounded by 2/(1−q), where
q is the Gaussian probability of (−1,1). Both constructions start at zero.
-/

namespace GaussianRiccati
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

def step (h p : ℝ) := 1+p/(1+p*h^2)
def limitAt (h : ℝ) := (1+sqrt (1+4/h^2))/2
def frozen (h : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => step h (frozen h n)

theorem scalar_update (h p : ℝ) (hp : 0 ≤ p) :
    p-p*h*(h*p*h+1)⁻¹*h*p+1 = step h p := by
  have hn : 0 < 1+p*h^2 := by positivity
  rw [show h*p*h+1=1+p*h^2 by ring]
  unfold step
  field_simp
  ring

private theorem positive (h : ℝ) : 0 < limitAt h := by unfold limitAt; positivity

private theorem quad {h : ℝ} (hh : h ≠ 0) : h^2*limitAt h*(limitAt h-1) = 1 := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 1+4/h^2)
  unfold limitAt
  field_simp [hh] at hs ⊢
  nlinarith [hs]

private theorem fixed {h : ℝ} (hh : h ≠ 0) : step h (limitAt h) = limitAt h := by
  have hn : 0 < 1+limitAt h*h^2 := by have := positive h; positivity
  unfold step
  field_simp
  nlinarith [quad hh]

private theorem frozen_nn (h : ℝ) (n : ℕ) : 0 ≤ frozen h n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => change 0 ≤ 1+frozen h n/(1+frozen h n*h^2); positivity

theorem frozen_limit {h : ℝ} (hh : h ≠ 0) : Tendsto (frozen h) atTop (𝓝 (limitAt h)) := by
  let l := limitAt h
  have hl : 0 < l := positive _
  let c := (1+l*h^2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : c < 1 := by
    apply inv_lt_one_of_one_lt₀; nlinarith [mul_pos hl (sq_pos_of_ne_zero hh)]
  have bound (n : ℕ) : |frozen h n-l| ≤ c^n*l := by
    induction n with
    | zero => simp [frozen,abs_of_pos hl]
    | succ n ih =>
      let p := frozen h n
      have hp : 0 ≤ p := frozen_nn _ _
      have hpos : 0 < 1+p*h^2 := by positivity
      have hpos' : 0 < 1+l*h^2 := by positivity
      have he : step h p - step h l = c * ((p-l)/(1+p*h^2)) := by
        dsimp [step,c]
        field_simp
        ring
      change |step h p-l| ≤ _
      have hdiff : step h p-l = c*((p-l)/(1+p*h^2)) := by
        calc step h p-l = step h p-step h l := by rw [show step h l = l from fixed hh]
             _ = _ := he
      rw [hdiff,abs_mul,abs_of_pos hc,abs_div,abs_of_pos hpos,pow_succ]
      have hd : |p-l|/(1+p*h^2) ≤ |p-l| := by
        apply div_le_self (abs_nonneg _)
        linarith [mul_nonneg hp (sq_nonneg h)]
      calc
        _ ≤ c*(c^n*l) := mul_le_mul_of_nonneg_left (hd.trans ih) hc.le
        _ = _ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) bound
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').mul_const l

private theorem lower {h : ℝ} (hh : 0 < h) : h⁻¹ ≤ limitAt h := by
  have hl := positive h
  have he := quad hh.ne'
  rw [inv_le_iff_one_le_mul₀ hh]
  by_contra! hn
  nlinarith [mul_self_lt_mul_self (mul_nonneg hl.le hh.le) hn,
    mul_nonneg (sq_nonneg h) hl.le]

theorem frozen_gaussian_mean_infinite : ¬ Integrable limitAt (gaussianReal 0 1) := by
  intro hi
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at hi
  simp only [toReal_gaussianPDF,smul_eq_mul] at hi
  have hcPDF : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (zero_le_one' ℝ))
    hcPDF.continuousOn
  let c := gaussianPDFReal 0 1 x
  have hc : 0 < c := gaussianPDFReal_pos _ _ _ one_ne_zero
  have hbound : IntegrableOn (fun t : ℝ => c*t⁻¹) (Ioo 0 1) := by
    apply hi.integrableOn.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hc.le (inv_nonneg.mpr ht.1.le))]
    exact mul_le_mul (hmin (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2.le⟩)) (lower ht.1) (inv_nonneg.mpr ht.1.le)
      (gaussianPDFReal_pos _ _ _ one_ne_zero).le
  have h := hbound.const_mul c⁻¹
  have h' : IntegrableOn (fun t : ℝ => t^(-1:ℝ)) (Ioo 0 1) := by
    simpa [IntegrableOn,Real.rpow_neg_one,← mul_assoc,hc.ne'] using h
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp h'
  linarith

abbrev normal := gaussianReal 0 1
def quiet := Ioo (-1:ℝ) 1
def q : ℝ := normal.real quiet
private theorem q_nn : 0 ≤ q := ENNReal.toReal_nonneg
private theorem q_lt : q < 1 := by
  have hsub : Ioo (1:ℝ) 2 ⊆ quietᶜ := fun x hx h => (not_lt_of_ge hx.1.le) h.2
  have hn : 0 < normal quietᶜ := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).pos_mono
    ((isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (by norm_num : (1:ℝ)<2))).trans_le (measure_mono hsub))
  have hl := ENNReal.toReal_pos hn.ne' (measure_ne_top normal quietᶜ)
  change 0 < normal.real quietᶜ at hl
  rw [probReal_compl_eq_one_sub (show MeasurableSet quiet from measurableSet_Ioo)] at hl
  exact sub_pos.mp hl

private theorem step_range (h p : ℝ) (hp : 0 ≤ p) :
    0 ≤ step h p ∧ step h p ≤ 1+p := by
  have hd : 1 ≤ 1+p*h^2 := by linarith [mul_nonneg hp (sq_nonneg h)]
  exact ⟨by unfold step; positivity,add_le_add_right (div_le_self hp hd) _⟩

private theorem frozen_meas (n : ℕ) : Measurable (fun h => frozen h n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => unfold frozen step; fun_prop

theorem frozen_gaussian_means_diverge :
    Tendsto (fun n => ∫ h, frozen h n ∂normal) atTop atTop := by
  have hm (h : ℝ) : Monotone (frozen h) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => simp [frozen,step]
    | succ n ih =>
      let p := frozen h n
      let b := frozen h (n+1)
      have hp : 0 ≤ p := frozen_nn _ _
      have hb : 0 ≤ b := frozen_nn _ _
      change 1+p/(1+p*h^2) ≤ 1+b/(1+b*h^2)
      apply add_le_add_right
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      change p ≤ b at ih
      nlinarith
  have hi (n : ℕ) : Integrable (fun h => frozen h n) normal := by
    apply (integrable_const (μ := normal) (n:ℝ)).mono' (frozen_meas n).aestronglyMeasurable
    apply ae_of_all
    intro h
    rw [Real.norm_eq_abs,abs_of_nonneg (frozen_nn h n)]
    induction n with
    | zero => simp [frozen]
    | succ n ih =>
      have hk := (step_range h (frozen h n) (frozen_nn _ _)).2
      change step h (frozen h n) ≤ _
      push_cast
      linarith
  have : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := normal)
    (f := fun n h => ENNReal.ofReal (frozen h n)) (F := fun h => ENNReal.ofReal (limitAt h))
    (fun n => (ENNReal.measurable_ofReal.comp (frozen_meas n)).aemeasurable)
    (ae_of_all _ fun h => ENNReal.ofReal_mono.comp (hm h))
    ((normal.ae_ne 0).mono (fun h hh => ENNReal.continuous_ofReal.continuousAt.tendsto.comp (frozen_limit hh)))
  have htop : ∫⁻ h, ENNReal.ofReal (limitAt h) ∂normal = ⊤ := by
    by_contra he
    exact frozen_gaussian_mean_infinite ((lintegral_ofReal_ne_top_iff_integrable
      (show Measurable limitAt by unfold limitAt; fun_prop).aestronglyMeasurable
      (ae_of_all _ fun h => (positive h).le)).mp he)
  rw [htop] at hlim
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  simpa only [ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all _ (fun h => frozen_nn h _))] using hlim

private theorem kernel_bound (p : ℝ) (hp : 0 ≤ p) :
    ∫ h, step h p ∂normal ≤ 2+q*p := by
  have hmeas : MeasurableSet quiet := measurableSet_Ioo
  have hi : Integrable (fun h => step h p) normal :=
    (integrable_const (1+p)).mono' ((show Measurable (fun h => step h p) by unfold step; fun_prop).aestronglyMeasurable) (ae_of_all _ fun h => by
      rw [Real.norm_eq_abs,abs_of_nonneg (step_range h p hp).1]; exact (step_range h p hp).2)
  have ht := (integrable_const (μ := normal) p).indicator hmeas
  calc
    _ ≤ ∫ h, 2+quiet.indicator (fun _ => p) h ∂normal := by
      apply integral_mono hi ((integrable_const _).add ht)
      intro h
      change step h p ≤ 2+quiet.indicator (fun _ => p) h
      by_cases hh : h ∈ quiet
      · rw [indicator_of_mem hh]
        linarith [(step_range h p hp).2]
      · rw [indicator_of_notMem hh,add_zero]
        have hsq : 1 ≤ h^2 := by
          change ¬(-1<h ∧ h<1) at hh
          by_cases hx : -1 < h
          · have hle : 1 ≤ h := le_of_not_gt (fun hlt => hh ⟨hx,hlt⟩)
            nlinarith [sq_nonneg (h-1)]
          · push Not at hx
            nlinarith [sq_nonneg (h+1)]
        have hle : p ≤ 1+p*h^2 := by nlinarith [mul_nonneg hp (sub_nonneg.mpr hsq)]
        have hd : 0 < 1+p*h^2 := by positivity
        unfold step
        linarith [(div_le_one hd).mpr hle]
    _ = _ := by rw [integral_add (integrable_const _) ht,integral_indicator hmeas]
                simp [q,smul_eq_mul]

private def update (x : ℝ × ℝ) := step x.2 x.1
private theorem update_meas : Measurable update := by unfold update step; fun_prop
noncomputable def iidLaw : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => ((iidLaw n).prod normal).map update

private theorem iid_probability (n : ℕ) : IsProbabilityMeasure (iidLaw n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac (0:ℝ)))
  | succ n ih =>
    apply Measure.isProbabilityMeasure_map update_meas.aemeasurable

theorem iid_gaussian_mean_bounded (n : ℕ) :
    Integrable id (iidLaw n) ∧ (∀ᵐ p ∂iidLaw n, 0 ≤ p) ∧
      (∫ p, p ∂iidLaw n) ≤ 2/(1-q) := by
  induction n with
  | zero =>
    have hb : 0 ≤ 2/(1-q) := div_nonneg (by norm_num) (sub_pos.mpr q_lt).le
    simpa [iidLaw,hb] using (integrable_dirac (f := id) (a := (0:ℝ)) (by simp))
  | succ n ih =>
    obtain ⟨hi,hn,hm⟩ := ih
    have := iid_probability n
    let μ := (iidLaw n).prod normal
    have hpos : ∀ᵐ x ∂μ, 0 ≤ x.1 := Measure.quasiMeasurePreserving_fst.ae hn
    have hnew : ∀ᵐ x ∂μ, 0 ≤ update x := hpos.mono (fun x hx => (step_range _ _ hx).1)
    have hInt : Integrable update μ :=
      ((integrable_const (μ := μ) (1:ℝ)).add (hi.comp_fst normal)).mono'
        update_meas.aestronglyMeasurable (hpos.mono (fun x hx => by
          change ‖step x.2 x.1‖ ≤ 1+x.1
          rw [Real.norm_eq_abs,abs_of_nonneg (step_range _ _ hx).1]; exact (step_range _ _ hx).2))
    refine ⟨(integrable_map_measure (by fun_prop) update_meas.aemeasurable).mpr hInt,
      (ae_map_iff update_meas.aemeasurable measurableSet_Ici).mpr hnew,?_⟩
    change (∫ p, p ∂μ.map update) ≤ _
    rw [integral_map update_meas.aemeasurable (by fun_prop)]
    calc
      _ = ∫ p, ∫ h, step h p ∂normal ∂iidLaw n := integral_prod _ hInt
      _ ≤ ∫ p, 2+q*p ∂iidLaw n := integral_mono_ae hInt.integral_prod_left
        ((integrable_const _).add (hi.const_mul q)) (hn.mono (fun p hp => kernel_bound p hp))
      _ = 2+q*(∫ p, p ∂iidLaw n) := by
        have hiq : Integrable (fun x : ℝ => q*x) (iidLaw n) := hi.const_mul q
        rw [integral_add (integrable_const (2:ℝ)) hiq,integral_const_mul]; simp
      _ ≤ 2+q*(2/(1-q)) := by exact add_le_add_right (mul_le_mul_of_nonneg_left hm q_nn) _
      _ = 2/(1-q) := by field_simp [(sub_pos.mpr q_lt).ne']; ring


end
end GaussianRiccati

theorem OMA.solution : type_of% @OMA.S_mo_184377.main := by
  intro n A Z H P h0 h k
  induction k with
  | zero => exact h0
  | succ k ih => simp [h k,ih]
