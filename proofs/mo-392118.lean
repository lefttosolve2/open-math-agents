import OMAStatements.S_mo_392118
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_392118

private noncomputable def gaussianTest (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * x ^ 2)

private noncomputable def gaussianDivergence (n : ℕ) (x : ℝ) : ℝ :=
  (1 + 2 * (n : ℝ)) * (x * gaussianTest n x)

private theorem gaussianTest_le_one (n : ℕ) (x : ℝ) : gaussianTest n x ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (sq_nonneg _))

private theorem gaussianTest_tendsto (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun n : ℕ ↦ gaussianTest n x) atTop (𝓝 0) := by
  have h : -(x ^ 2) < 0 := neg_neg_of_pos (sq_pos_of_ne_zero hx)
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  convert Real.tendsto_exp_atBot.comp (hcast.const_mul_atTop_of_neg h) using 1
  funext n
  simp [gaussianTest, neg_mul, mul_comm]

private theorem normalDensity_nonneg (v : ℝ≥0) (x : ℝ) :
    0 ≤ normalDensity v x := by
  unfold normalDensity
  positivity

private theorem normalDensity_measurable (v : ℝ≥0) : Measurable (normalDensity v) := by
  unfold normalDensity
  fun_prop

private theorem normal_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂centeredNormal 1) = ∫ x, normalDensity 1 x * f x := by
  rw [centeredNormal, if_neg one_ne_zero, integral_withDensity_eq_integral_toReal_smul
    (normalDensity_measurable 1).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [smul_eq_mul, normalDensity_nonneg]

private theorem integrable_normalDensity (v : ℝ≥0) (hv : v ≠ 0)
    [IsFiniteMeasure (centeredNormal v)] :
    Integrable (normalDensity v) := by
  have h := integrable_const (μ := centeredNormal v) (1 : ℝ)
  rw [centeredNormal, if_neg hv, integrable_withDensity_iff_integrable_smul'
    (normalDensity_measurable v).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h
  simpa [smul_eq_mul, normalDensity_nonneg] using h

private theorem normal_memLp_two [IsFiniteMeasure (centeredNormal 2)] :
    MemLp id 2 (centeredNormal 1) := by
  suffices h : Integrable (fun x : ℝ ↦ x ^ 2) (centeredNormal 1) by
    apply (memLp_norm_rpow_iff (q := 2) (p := 2) (f := id)
      measurable_id.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top).1
    simpa [div_eq_mul_inv, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top] using
      (memLp_one_iff_integrable.mpr h)
  rw [centeredNormal, if_neg one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (normalDensity_measurable 1).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (normalDensity_nonneg 1 _), smul_eq_mul]
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let d : ℝ := (Real.sqrt (4 * Real.pi))⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  refine ((integrable_normalDensity 2 (by norm_num)).const_mul (4 * c / d)).mono'
    (by unfold normalDensity; fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (normalDensity_nonneg 1 _) (sq_nonneg _))]
  have h1 : normalDensity 1 x = c * Real.exp (-(x ^ 2) / 2) := by
    simp [normalDensity, c]
  have h2 : normalDensity 2 x = d * Real.exp (-(x ^ 2) / 4) := by
    unfold normalDensity d
    rw [show ((2 : ℝ≥0) : ℝ) = 2 by norm_num]
    rw [show (2 : ℝ) * Real.pi * 2 = 4 * Real.pi by ring, show (2 : ℝ) * 2 = 4 by norm_num]
  rw [h1, h2]
  have hx : x ^ 2 ≤ 4 * Real.exp (x ^ 2 / 4) := by
    linarith [Real.add_one_le_exp (x ^ 2 / 4)]
  calc
    c * Real.exp (-(x ^ 2) / 2) * x ^ 2 ≤
        c * Real.exp (-(x ^ 2) / 2) * (4 * Real.exp (x ^ 2 / 4)) :=
      mul_le_mul_of_nonneg_left hx (by dsimp [c]; positivity)
    _ = (4 * c / d) * (d * Real.exp (-(x ^ 2) / 4)) := by
      have he : Real.exp (-(x ^ 2) / 2) * Real.exp (x ^ 2 / 4) =
          Real.exp (-(x ^ 2) / 4) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [show c * Real.exp (-(x ^ 2) / 2) * (4 * Real.exp (x ^ 2 / 4)) =
        4 * c * (Real.exp (-(x ^ 2) / 2) * Real.exp (x ^ 2 / 4)) by ring, he]
      field_simp

private theorem gaussianDivergence_total (n : ℕ) :
    (∫ x, gaussianDivergence n x ∂centeredNormal 1) = 0 := by
  rw [normal_integral]
  let f : ℝ → ℝ := fun x ↦ normalDensity 1 x * gaussianDivergence n x
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding f
  have hodd (x : ℝ) : f (-x) = -f x := by simp [f, normalDensity, gaussianDivergence, gaussianTest]
  change (∫ x, f (-x)) = (∫ x, f x) at h
  simp only [hodd, integral_neg] at h
  exact (show (∫ x, f x) = 0 by linarith)

private theorem normalDensity_one (x : ℝ) :
    normalDensity 1 x = (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
  unfold normalDensity
  rw [NNReal.coe_one, mul_one, mul_one, show -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]

private theorem normal_shift [IsProbabilityMeasure (centeredNormal 1)] (a : ℝ) :
    Integrable (fun x ↦ normalDensity 1 (x - a)) ∧
      (∫ x : ℝ, normalDensity 1 (x - a)) = 1 := by
  have hpres := measurePreserving_add_right (volume : Measure ℝ) (-a)
  have hm := hpres.integrable_comp_of_integrable (integrable_normalDensity 1 one_ne_zero)
  have he := hpres.integral_comp (MeasurableEquiv.addRight (-a)).measurableEmbedding (normalDensity 1)
  have hnorm : (∫ x, normalDensity 1 x) = 1 := by
    have h := normal_integral (fun _ ↦ (1 : ℝ))
    simpa [Measure.real] using h.symm
  exact ⟨by simpa [Function.comp_def, sub_eq_add_neg] using hm,
    by simpa [sub_eq_add_neg, hnorm] using he⟩

private theorem integral_gaussian_jump [IsProbabilityMeasure (centeredNormal 1)] :
    (∫ y, Real.exp (y / 2 - 1 / 4) - 1 ∂centeredNormal 1) =
      Real.exp (-1 / 8) - 1 := by
  rw [normal_integral]
  have hexp (x : ℝ) : normalDensity 1 x * Real.exp (x / 2 - 1 / 4) =
      Real.exp (-1 / 8) * normalDensity 1 (x - 1 / 2) := by
    simp only [normalDensity_one]
    rw [mul_assoc, ← Real.exp_add, mul_comm (Real.exp (-1 / 8)), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [mul_sub, mul_one, hexp]
  rw [integral_sub ((normal_shift (1 / 2)).1.const_mul _) (integrable_normalDensity 1 one_ne_zero),
    integral_const_mul, (normal_shift (1 / 2)).2, mul_one]
  simpa using (normal_shift 0).2

private theorem gaussianDivergence_positive (n : ℕ) :
    (∫ x, (Ioi (0 : ℝ)).indicator (gaussianDivergence n) x ∂centeredNormal 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
  let b : ℝ := (n : ℝ) + 1 / 2
  have hb : 0 < b := by dsimp [b]; positivity
  let p : ℝ → ℝ := fun x ↦ Real.exp (-b * x ^ 2)
  have hderiv (x : ℝ) : HasDerivAt p (-(2 * b) * (x * p x)) x := by
    unfold p
    convert (((hasDerivAt_id x).pow 2).const_mul (-b)).exp using 1 <;>
      (simp [Pi.pow_apply] <;> ring)
  have hlim : Tendsto p atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have hs : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    exact hs.const_mul_atTop_of_neg (neg_neg_of_pos hb)
  have hle (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : -(2 * b) * (x * p x) ≤ 0 := by
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hx.le (Real.exp_pos _).le)
  have hcal := integral_Ioi_of_hasDerivAt_of_nonpos' (fun x _ ↦ hderiv x) hle hlim
  have hp : p 0 = 1 := by simp [p]
  rw [hp, zero_sub] at hcal
  have hint : (∫ x in Ioi (0 : ℝ), (2 * b) * (x * p x)) = 1 := by
    simp only [neg_mul, integral_neg] at hcal
    linarith
  rw [normal_integral]
  have heq (x : ℝ) :
      normalDensity 1 x * (Ioi (0 : ℝ)).indicator (gaussianDivergence n) x =
        (Ioi (0 : ℝ)).indicator
          (fun y ↦ (Real.sqrt (2 * Real.pi))⁻¹ * ((2 * b) * (y * p y))) x := by
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem hx, normalDensity, NNReal.coe_one, mul_one,
        gaussianDivergence, gaussianTest, p]
      have he : Real.exp (-(x ^ 2) / 2) * Real.exp (-(n : ℝ) * x ^ 2) = Real.exp (-b * x ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [b]
        ring
      rw [← he]
      dsimp [b]
      ring
    · simp [hx]
  simp_rw [heq]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul, hint, mul_one]


section Counterexample

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

private noncomputable def coefficient (X : Ω → ℝ) (ω : Ω) : ℝ :=
  if 0 < X ω then 1 else 0

omit [MeasurableSpace Ω] in
private theorem measurable_coefficient {m : MeasurableSpace Ω} {X : Ω → ℝ}
    (hX : Measurable[m] X) : Measurable[m] (coefficient X) :=
  Measurable.ite (measurableSet_lt measurable_const hX) measurable_const measurable_const

/-- Switch on the drift after time 1 when the observed Brownian value is positive. -/
private noncomputable def integrand (X : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if 1 < t ∧ t ≤ 2 then coefficient X ω else 0

omit [MeasurableSpace Ω] in
private theorem history_measurable {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[history B t] (B s) := by
  let ι : Iic t := ⟨s, hst⟩
  have hc : Measurable[history B t] (fun ω (u : Iic t) ↦ B u ω) := comap_measurable _
  exact (measurable_pi_apply (X := fun _ : Iic t ↦ ℝ) ι).comp hc

omit [MeasurableSpace Ω] in
private theorem progressive_integrand :
    ProgressivelyMeasurable B (integrand (B 1)) := by
  intro i
  by_cases hi : 1 ≤ i
  · have hX : Measurable[history B i] (B 1) := history_measurable hi
    have ht : Measurable[Subtype.instMeasurableSpace.prod (history B i)]
        (fun p : Iic i × Ω ↦ (p.1 : ℝ≥0)) :=
      measurable_subtype_coe.comp measurable_fst
    have htime : MeasurableSet[Subtype.instMeasurableSpace.prod (history B i)]
        {p : Iic i × Ω | (p.1 : ℝ≥0) ∈ Ioc (1 : ℝ≥0) 2} :=
      measurableSet_Ioc.preimage ht
    exact Measurable.ite htime ((measurable_coefficient hX).comp measurable_snd) measurable_const
  · have heq (p : Iic i × Ω) : integrand (B 1) p.1 p.2 = 0 := by
      have h : (p.1 : ℝ≥0) ≤ 1 := p.1.property.trans (le_of_lt (lt_of_not_ge hi))
      simp [integrand, not_lt_of_ge h]
    simp_rw [heq]
    exact measurable_const

omit [IsProbabilityMeasure P] in
private theorem law_at_time (hB : ∀ t, StronglyMeasurable (B t))
    (hb : IsWienerProcess P B) (t : ℝ≥0) :
    MeasurePreserving (B t) P (centeredNormal t) := by
  have h := hb.incrementLaw 0 t zero_le
  rw [tsub_zero] at h
  exact h.congr (hB t).measurable (hb.startsAtZero.mono fun ω hω ↦ by simp [hω])

private theorem probability_normal (hB : ∀ t, StronglyMeasurable (B t))
    (hb : IsWienerProcess P B) (t : ℝ≥0) : IsProbabilityMeasure (centeredNormal t) := by
  have h := law_at_time hB hb t
  rw [← h.map_eq]
  exact Measure.isProbabilityMeasure_map h.measurable.aemeasurable

private theorem ito_integrand (hB : ∀ t, StronglyMeasurable (B t))
    (hb : IsWienerProcess P B) :
    IsItoIntegral P B 2 (integrand (B 1))
      (fun ω ↦ coefficient (B 1) ω * (B 2 ω - B 1 ω)) := by
  let a : ℕ → Ω → ℝ := fun i ω ↦ if i = 1 then coefficient (B 1) ω else 0
  let t : ℕ → ℝ≥0 := fun i ↦ i
  have hcm := measurable_coefficient (hB 1).measurable
  have hcoef (ω : Ω) : |coefficient (B 1) ω| ≤ 1 := by
    by_cases h : 0 < B 1 ω <;> simp [coefficient, h]
  have hs : (2 : ℝ≥0) - 1 = 1 := by
    ext
    rw [NNReal.coe_sub (by norm_num)]
    norm_num
  have hYlaw : MeasurePreserving (fun ω ↦ B 2 ω - B 1 ω) P (centeredNormal 1) := by
    simpa only [hs] using hb.incrementLaw 1 2 (by norm_num)
  have : IsProbabilityMeasure (centeredNormal 2) := probability_normal hB hb 2
  have hY : MemLp (fun ω ↦ B 2 ω - B 1 ω) 2 P :=
    normal_memLp_two.comp_measurePreserving hYlaw
  refine ⟨hY.of_le (hcm.mul ((hB 2).measurable.sub (hB 1).measurable)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_), ⟨fun _ ↦ 2, fun _ ↦ t, fun _ ↦ a, ?_, ?_, ?_⟩⟩
  · simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hcoef ω)
  · intro _
    refine ⟨by simp [t], by norm_num [t], ?_, ?_⟩
    · intro i _ j _ hij
      change (i : ℝ≥0) < (j : ℝ≥0)
      exact_mod_cast hij
    · intro i hi
      by_cases h : i = 1
      · subst i
        change Measurable[history B (t 1)] (a 1) ∧ MemLp (a 1) 2 P
        rw [show t 1 = 1 by norm_num [t]]
        simpa [a] using
          (show Measurable[history B 1] (coefficient (B 1)) ∧
              MemLp (coefficient (B 1)) 2 P from
            ⟨measurable_coefficient (history_measurable le_rfl),
              MemLp.of_bound hcm.aestronglyMeasurable 1 (ae_of_all _ hcoef)⟩)
      · simp [a, h]
  · have hs (u : ℝ≥0) (ω : Ω) : stepProcess 2 t a u ω = integrand (B 1) u ω := by
      norm_num [stepProcess, Finset.sum_range_succ, t, a, integrand]
    simpa only [hs, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero,
      lintegral_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (𝓝 0))
  · have hs (ω : Ω) :
        stepIntegral B 2 t a ω = coefficient (B 1) ω * (B 2 ω - B 1 ω) := by
      norm_num [stepIntegral, Finset.sum_range_succ, t, a]
    simpa only [hs, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero,
      lintegral_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (𝓝 0))

omit [MeasurableSpace Ω] in
private theorem integrand_sq (X : Ω → ℝ) (ω : Ω) :
    (fun u : ℝ ↦ (integrand X u.toNNReal ω) ^ 2) =
      (Ioc (1 : ℝ) 2).indicator (fun _ ↦ coefficient X ω ^ 2) := by
  funext u
  have hu : (1 : ℝ≥0) < u.toNNReal ↔ 1 < u := by
    simpa only [← not_le] using not_congr (Real.toNNReal_le_one (r := u))
  have hu' : u.toNNReal ≤ (2 : ℝ≥0) ↔ u ≤ 2 := by norm_num
  simp [integrand, hu, hu', Set.indicator, mem_Ioc, apply_ite (fun y : ℝ ↦ y ^ 2)]

omit [MeasurableSpace Ω] in
private theorem step_energy (X : Ω → ℝ) (ω : Ω) :
    energy 2 (integrand X) ω = coefficient X ω ^ 2 := by
  rw [energy, integrand_sq, integral_indicator measurableSet_Ioc, timeMeasure]
  have hs : Ioc (1 : ℝ) 2 ⊆ Ioc 0 (↑(2 : ℝ≥0)) := by
    intro x hx
    exact ⟨by linarith [hx.1], by simpa using hx.2⟩
  rw [Measure.restrict_restrict_of_subset hs, integral_const]
  norm_num [Measure.real, Real.volume_Ioc]

private theorem novikov_integrand {X : Ω → ℝ} (hX : Measurable X) :
    Novikov P 2 (integrand X) := by
  have : IsFiniteMeasure (timeMeasure 2) :=
    ⟨by simp [timeMeasure, Real.volume_Ioc]⟩
  refine ⟨ae_of_all _ fun ω ↦ ?_, ?_⟩
  · rw [integrand_sq]
    exact (integrable_const _).indicator measurableSet_Ioc
  · simp_rw [step_energy]
    have hm : Measurable (fun ω ↦ Real.exp (coefficient X ω ^ 2 / 2)) :=
      Real.measurable_exp.comp (((measurable_coefficient hX).pow_const 2).div_const 2)
    refine (integrable_const (Real.exp (1 / 2))).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    by_cases h : 0 < X ω
    · simp [coefficient, h]
    · simp only [coefficient, h, if_false, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
      exact Real.exp_le_exp.mpr (by norm_num)

end Counterexample


section WeakDerivative

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

omit [MeasurableSpace Ω] in
private theorem gaussianDivergence_cylinder (n : ℕ) :
    divergence B 1 (fun _ : Fin 1 ↦ 1) (fun z ↦ gaussianTest n (z 0)) =
      fun ω ↦ gaussianDivergence n (B 1 ω) := by
  funext ω
  have h : HasDerivAt (fun t : ℝ ↦ gaussianTest n (B 1 ω + t))
      (-(2 * (n : ℝ)) * (B 1 ω * gaussianTest n (B 1 ω))) 0 := by
    unfold gaussianTest
    convert ((((hasDerivAt_id (0 : ℝ)).const_add (B 1 ω)).pow 2).const_mul (-(n : ℝ))).exp
      using 1 <;> (simp <;> ring)
  simp only [divergence, cylinder, min_self, NNReal.coe_one, mul_one, h.deriv, gaussianDivergence]
  ring

private theorem no_weak_gradient (hB : ∀ t, StronglyMeasurable (B t))
    (hb : IsWienerProcess P B) :
    ¬ HasFiniteMalliavinEnergy P B 2
        (rootExponential 2 (integrand (B 1))
          (fun ω ↦ coefficient (B 1) ω * (B 2 ω - B 1 ω))) := by
  rintro ⟨hF, G, _, hG⟩
  let X := B 1
  let Y : Ω → ℝ := fun ω ↦ B 2 ω - B 1 ω
  let F := rootExponential 2 (integrand X) (fun ω ↦ coefficient X ω * Y ω)
  let g := direction 2 1 G
  let ψ (n : ℕ) (z : Fin 1 → ℝ) : ℝ := gaussianTest n (z 0)
  let Q : ℝ → ℝ := fun y ↦ Real.exp (y / 2 - 1 / 4) - 1
  have hXm : Measurable X := (hB 1).measurable
  have hYm : Measurable Y := (hB 2).measurable.sub (hB 1).measurable
  have hX : MeasurePreserving X P (centeredNormal 1) := law_at_time hB hb 1
  have : IsProbabilityMeasure (centeredNormal 1) := probability_normal hB hb 1
  have : IsProbabilityMeasure (centeredNormal 2) := probability_normal hB hb 2
  have hY : MeasurePreserving Y P (centeredNormal 1) := by
    have hs : (2 : ℝ≥0) - 1 = 1 := by
      ext
      rw [NNReal.coe_sub (by norm_num)]
      norm_num
    simpa only [hs] using hb.incrementLaw 1 2 (by norm_num)
  have hXY : X ⟂ᵢ[P] Y := by
    let one : Iic (1 : ℝ≥0) := ⟨1, by simp⟩
    have hEval : Measurable (fun b : Iic (1 : ℝ≥0) → ℝ ↦ b one) :=
      measurable_pi_apply (X := fun _ : Iic (1 : ℝ≥0) ↦ ℝ) one
    exact (hb.incrementIndependent 1 2 (by norm_num)).comp hEval measurable_id
  have hXL2 : MemLp X 2 P :=
    normal_memLp_two.comp_measurePreserving hX
  have hX0 : ∀ᵐ ω ∂P, X ω ≠ 0 := by
    have ha : ∀ᵐ x ∂centeredNormal 1, x ≠ 0 := by
      rw [ae_iff, centeredNormal, if_neg one_ne_zero]
      apply withDensity_absolutelyContinuous
      simp
    rwa [← hX.map_eq, ae_map_iff hX.measurable.aemeasurable (by measurability)] at ha
  have hFpoint (ω : Ω) :
      F ω = 1 + if 0 < X ω then Q (Y ω) else 0 := by
    rw [show F ω =
      Real.exp ((coefficient X ω * Y ω - energy 2 (integrand X) ω / 2) / 2) from rfl,
      step_energy]
    by_cases h : 0 < X ω
    · simp only [coefficient, h, if_true, one_pow, one_mul, Q]
      rw [show (Y ω - 1 / 2) / 2 = Y ω / 2 - 1 / 4 by ring]
      ring
    · simp [coefficient, h]
  have hgaussianTest (n : ℕ) : Measurable (gaussianTest n) := by unfold gaussianTest; fun_prop
  have hdiv (n : ℕ) : Measurable (gaussianDivergence n) := by
    unfold gaussianDivergence gaussianTest
    fun_prop
  have hdivLp (n : ℕ) : MemLp (fun ω ↦ gaussianDivergence n (X ω)) 2 P := by
    refine (hXL2.const_mul (1 + 2 * (n : ℝ))).of_le
      ((hdiv n).comp hXm).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hbpos : 0 < gaussianTest n (X ω) := Real.exp_pos _
    simp only [gaussianDivergence, Real.norm_eq_abs, abs_mul, abs_of_pos hbpos]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg _) (gaussianTest_le_one n (X ω))
  have hGI := hG 1 (by norm_num)
  have hweak (n : ℕ) :
      (∫ ω, g ω * gaussianTest n (X ω) ∂P) =
        ∫ ω, F ω * gaussianDivergence n (X ω) ∂P := by
    have hψ : ContDiff ℝ 1 (ψ n) := by unfold ψ gaussianTest; fun_prop
    have htest : MemLp (cylinder B (fun _ : Fin 1 ↦ 1) (ψ n)) 2 P := by
      refine MemLp.of_bound ((hgaussianTest n).comp hXm).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      change ‖gaussianTest n (X ω)‖ ≤ 1
      have hbpos : 0 < gaussianTest n (X ω) := Real.exp_pos _
      rw [Real.norm_eq_abs, abs_of_pos hbpos]
      exact gaussianTest_le_one n (X ω)
    have htestdiv : MemLp (divergence B 1 (fun _ : Fin 1 ↦ 1) (ψ n)) 2 P := by
      simpa only [ψ, gaussianDivergence_cylinder, X] using hdivLp n
    have heq := hGI.2 1 (fun _ ↦ 1) (fun _ ↦ by norm_num) (ψ n) hψ htest htestdiv
    simpa only [ψ, gaussianDivergence_cylinder, g, X, F, Y, cylinder] using heq
  have hlimit : Tendsto (fun n ↦ ∫ ω, g ω * gaussianTest n (X ω) ∂P) atTop (𝓝 0) := by
    have hg : Integrable g P := hGI.1.integrable (by norm_num)
    have h := tendsto_integral_of_dominated_convergence
      (μ := P) (f := fun _ : Ω ↦ (0 : ℝ)) (fun ω ↦ ‖g ω‖)
      (fun n ↦ hg.aestronglyMeasurable.mul ((hgaussianTest n).comp hXm).aestronglyMeasurable) hg.norm
      (fun n ↦ ae_of_all _ fun ω ↦ by
        change ‖g ω * gaussianTest n (X ω)‖ ≤ ‖g ω‖
        have hbpos : 0 < gaussianTest n (X ω) := Real.exp_pos _
        rw [norm_mul, Real.norm_eq_abs (gaussianTest n (X ω)), abs_of_pos hbpos]
        exact mul_le_of_le_one_right (norm_nonneg _) (gaussianTest_le_one n (X ω)))
      (hX0.mono fun ω hω ↦ by simpa using (gaussianTest_tendsto (X ω) hω).const_mul (g ω))
    simpa using h
  have hrhs (n : ℕ) :
      (∫ ω, F ω * gaussianDivergence n (X ω) ∂P) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-1 / 8) - 1) := by
    let D := gaussianDivergence n
    let Dpos := (Ioi (0 : ℝ)).indicator D
    have hDpos : Measurable Dpos := (hdiv n).indicator measurableSet_Ioi
    have hQm : Measurable Q := by unfold Q; fun_prop
    have hsplit (ω : Ω) : F ω * D (X ω) = D (X ω) + Dpos (X ω) * Q (Y ω) := by
      rw [hFpoint]
      by_cases h : 0 < X ω
      · simp [Dpos, h]
        ring
      · simp [Dpos, h]
    have hDint : Integrable (fun ω ↦ D (X ω)) P := (hdivLp n).integrable (by norm_num)
    have hPint : Integrable (fun ω ↦ Dpos (X ω) * Q (Y ω)) P := by
      refine ((hF.integrable_mul (hdivLp n)).sub hDint).congr (ae_of_all _ fun ω ↦ ?_)
      change F ω * D (X ω) - D (X ω) = _
      rw [hsplit]
      ring
    change (∫ ω, F ω * D (X ω) ∂P) = _
    simp_rw [hsplit]
    have hDmap : (∫ ω, D (X ω) ∂P) = ∫ x, D x ∂centeredNormal 1 := by
      have hmap := integral_map (μ := P) hX.measurable.aemeasurable (hdiv n).aestronglyMeasurable
      rw [hX.map_eq] at hmap
      exact hmap.symm
    have hprod : (∫ ω, Dpos (X ω) * Q (Y ω) ∂P) =
        (∫ x, Dpos x ∂centeredNormal 1) * (∫ y, Q y ∂centeredNormal 1) := by
      have hm := hXY.map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable
      rw [hX.map_eq, hY.map_eq] at hm
      have hmap : (∫ ω, Dpos (X ω) * Q (Y ω) ∂P) =
          ∫ z : ℝ × ℝ, Dpos z.1 * Q z.2 ∂(centeredNormal 1).prod (centeredNormal 1) := by
        have h := integral_map (μ := P) (hXm.prodMk hYm).aemeasurable
          (hDpos.comp measurable_fst |>.mul (hQm.comp measurable_snd)).aestronglyMeasurable
        rw [hm] at h
        exact h.symm
      rw [hmap, integral_prod_mul]
    have hQmap : (∫ y, Q y ∂centeredNormal 1) = Real.exp (-1 / 8) - 1 :=
      integral_gaussian_jump
    rw [integral_add hDint hPint, hprod, hDmap, hQmap]
    simp [D, Dpos, gaussianDivergence_total, gaussianDivergence_positive]
  have hconstant : ∀ n, (∫ ω, g ω * gaussianTest n (X ω) ∂P) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-1 / 8) - 1) :=
    fun n ↦ (hweak n).trans (hrhs n)
  simp_rw [hconstant] at hlimit
  have hz := tendsto_nhds_unique tendsto_const_nhds hlimit
  have hp : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  have he : Real.exp (-1 / 8) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact (mul_neg_of_pos_of_neg hp (sub_neg.mpr he)).ne hz

end WeakDerivative

end OMA.S_mo_392118

theorem OMA.solution : type_of% @OMA.S_mo_392118.main := by
  intro Ω _ P _ B hb hB h
  have hIto := OMA.S_mo_392118.ito_integrand hB hb
  exact OMA.S_mo_392118.no_weak_gradient hB hb
    (h 2 (by norm_num) _ _ OMA.S_mo_392118.progressive_integrand
      (OMA.S_mo_392118.novikov_integrand (hB 1).measurable) hIto)
