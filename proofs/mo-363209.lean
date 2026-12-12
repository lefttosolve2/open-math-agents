import OMAStatements.S_mo_363209
import Mathlib
-- Credit: @pankajarm

open ProbabilityTheory MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace OMA.P363209

/-- dyadic points `(k+1)/2^n` in the unit interval -/
noncomputable def dpt (n k : ℕ) : unitInterval :=
  Set.projIcc (0:ℝ) 1 zero_le_one (((k:ℝ) + 1) / 2 ^ n)

/-- right Riemann sums along dyadic partitions -/
noncomputable def riem (g : unitInterval → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), (1 / (2:ℝ) ^ n) * g (dpt n k)

lemma integral_unit_eq (g : unitInterval → ℝ) :
    ∫ u : unitInterval, g u = ∫ x in (0:ℝ)..1, g (Set.projIcc 0 1 zero_le_one x) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  have := unitInterval.measurePreserving_coe.integral_comp
    unitInterval.measurableEmbedding_coe (fun x => g (Set.projIcc 0 1 zero_le_one x))
  simp only [Set.projIcc_val] at this
  exact this

lemma riem_tendsto (g : unitInterval → ℝ) (hg : Continuous g) :
    Tendsto (riem g) atTop (𝓝 (∫ u : unitInterval, g u)) := by
  set h : ℝ → ℝ := fun x => g (Set.projIcc 0 1 zero_le_one x) with hh
  have hcont : Continuous h := hg.comp continuous_projIcc
  have huc : UniformContinuousOn h (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn
  rw [integral_unit_eq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδh⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (by positivity)
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1/2:ℝ) < 1)
  refine ⟨N0, fun n hn => ?_⟩
  set N : ℕ := 2 ^ n with hN
  have hNpos : (0:ℝ) < N := by positivity
  have hNR : (N:ℝ) = 2 ^ n := by simp [hN]
  have hstep : 1 / (N:ℝ) < δ := by
    rw [hNR]
    calc 1 / (2:ℝ) ^ n = (1/2) ^ n := by rw [one_div_pow]
      _ ≤ (1/2) ^ N0 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ < δ := hN0
  let a : ℕ → ℝ := fun k => (k:ℝ) / N
  have hsum : ∑ k ∈ Finset.range N, ∫ x in a k..a (k+1), h x = ∫ x in (0:ℝ)..1, h x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals]
    · simp [a, hNpos.ne']
    · intro k _
      exact hcont.intervalIntegrable _ _
  have hpt : ∀ k ∈ Finset.range N, h (a (k+1)) = g (dpt n k) := by
    intro k _
    simp only [h, a, dpt, hNR]
    push_cast
    rfl
  rw [Real.dist_eq, riem, ← hsum, ← Finset.sum_sub_distrib]
  have hbound : ∀ k ∈ Finset.range N,
      |(1 / (2:ℝ) ^ n) * g (dpt n k) - ∫ x in a k..a (k+1), h x| ≤ ε / 2 * (1 / N) := by
    intro k hk
    have hk' : (k:ℝ) + 1 ≤ N := by
      have := Finset.mem_range.1 hk
      exact_mod_cast this
    have hak : a k ≤ a (k+1) := by
      simp only [a]; push_cast
      exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    have hlen : a (k+1) - a k = 1 / N := by simp only [a]; push_cast; field_simp; ring
    have e1 : (1 / (2:ℝ) ^ n) * g (dpt n k) = ∫ x in a k..a (k+1), h (a (k+1)) := by
      rw [intervalIntegral.integral_const, hlen, ← hpt k hk, hNR, smul_eq_mul]
    rw [e1, ← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)]
    rw [← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k+1))
      (C := ε / 2) (f := fun x => h (a (k+1)) - h x) ?_
    · rw [abs_of_nonneg (sub_nonneg.2 hak), hlen] at this
      exact this
    · intro x hx
      rw [uIoc_of_le hak] at hx
      have ha0 : 0 ≤ a k := by simp only [a]; positivity
      have ha1 : a (k+1) ≤ 1 := by
        simp only [a]; push_cast; rw [div_le_one hNpos]; exact hk'
      have hx0 : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hb : a (k+1) ∈ Icc (0:ℝ) 1 := ⟨by linarith, ha1⟩
      have hd : dist (a (k+1)) x < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.2])]
        linarith [hx.1]
      have := hδh _ hb _ hx0 hd
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]
      exact this.le
  calc |∑ k ∈ Finset.range N, ((1 / (2:ℝ) ^ n) * g (dpt n k) - ∫ x in a k..a (k+1), h x)|
      ≤ ∑ k ∈ Finset.range N, |(1 / (2:ℝ) ^ n) * g (dpt n k) - ∫ x in a k..a (k+1), h x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, ε / 2 * (1 / N) := Finset.sum_le_sum hbound
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ < ε := by linarith

lemma cont_integrable (f : unitInterval → ℝ) (hf : Continuous f) : Integrable f :=
  integrableOn_univ.1 (hf.continuousOn.integrableOn_compact isCompact_univ)

lemma measurable_riem (F : unitInterval → (unitInterval → ℝ) × ℝ → ℝ)
    (hF : ∀ u, Measurable (F u)) (n : ℕ) :
    Measurable (fun p : (unitInterval → ℝ) × ℝ => riem (fun u => F u p) n) := by
  unfold riem
  refine Finset.measurable_sum _ (fun k _ => ?_)
  exact measurable_const.mul (hF _)

/-- the path functional, defined through Riemann sums so that it is measurable -/
noncomputable def Gfun (σ q : ℝ) (p : (unitInterval → ℝ) × ℝ) : ℝ≥0∞ :=
  (liminf (fun n => ENNReal.ofReal
    (riem (fun u => Real.exp (σ * p.1 u + u.val * p.2)) n)) atTop) ^ q

lemma measurable_Gfun (σ q : ℝ) : Measurable (Gfun σ q) := by
  unfold Gfun
  refine Measurable.pow_const (Measurable.liminf (fun n => ?_)) _
  refine ENNReal.measurable_ofReal.comp ?_
  refine measurable_riem (fun u p => Real.exp (σ * p.1 u + u.val * p.2)) (fun u => ?_) n
  exact Real.measurable_exp.comp ((measurable_const.mul
    ((measurable_pi_apply u).comp measurable_fst)).add (measurable_const.mul measurable_snd))

lemma Gfun_eq (σ q : ℝ) (hq : 0 ≤ q) (y : unitInterval → ℝ) (hy : Continuous y) (w : ℝ) :
    Gfun σ q (y, w) = ENNReal.ofReal ((∫ u : unitInterval, Real.exp (σ * y u + u.val * w)) ^ q) := by
  unfold Gfun
  have hc : Continuous (fun u : unitInterval => Real.exp (σ * y u + u.val * w)) := by fun_prop
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp (riem_tendsto _ hc)
  have e := ht.liminf_eq
  simp only [Function.comp_def] at e
  rw [e]
  rw [ENNReal.ofReal_rpow_of_nonneg _ hq]
  exact integral_nonneg (fun u => (Real.exp_pos _).le)

lemma time_le (u : unitInterval) : OMA.S_mo_363209.time u ≤ 1 := by
  show (⟨u.val, u.property.1⟩ : ℝ≥0) ≤ 1
  exact_mod_cast u.property.2

lemma coe_time (u : unitInterval) : ((OMA.S_mo_363209.time u : ℝ≥0) : ℝ) = u.val := rfl

lemma indep_bridge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    IndepFun (fun ω (u : unitInterval) => B (OMA.S_mo_363209.time u) ω - u.val * B 1 ω)
      (B 1) P := by
  let Y : unitInterval → Ω → ℝ := fun u ω => B (OMA.S_mo_363209.time u) ω - u.val * B 1 ω
  let Z : Unit → Ω → ℝ := fun _ ω => B 1 ω
  have hG : IsGaussianProcess (Sum.elim Y Z) P := by
    apply hB.isGaussianProcess.of_isGaussianProcess
    rintro (u | _)
    · exact ⟨{OMA.S_mo_363209.time u, 1}, LinearMap.toContinuousLinearMap
        { toFun x := x ⟨OMA.S_mo_363209.time u, by simp⟩ - u.val * x ⟨1, by simp⟩
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring }, by intro ω; simp [Y]⟩
    · exact ⟨{1}, LinearMap.toContinuousLinearMap
        { toFun x := x ⟨1, by simp⟩
          map_add' x y := by simp
          map_smul' c x := by simp }, by intro ω; simp [Z]⟩
  have hmY : ∀ u, AEMeasurable (Y u) P := fun u =>
    ((hm _).sub (measurable_const.mul (hm 1))).aemeasurable
  have hmZ : ∀ i, AEMeasurable (Z i) P := fun _ => (hm 1).aemeasurable
  have hcov : ∀ u i, cov[Y u, Z i; P] = 0 := by
    intro u i
    have h1 : MemLp (B (OMA.S_mo_363209.time u)) 2 P :=
      (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    have h2 : MemLp (B 1) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    show cov[fun ω => B (OMA.S_mo_363209.time u) ω - u.val * B 1 ω, fun ω => B 1 ω; P] = 0
    rw [covariance_fun_sub_left h1 (h2.const_mul _) h2]
    rw [covariance_const_mul_left]
    rw [hB.covariance_fun_eval, hB.covariance_fun_eval, min_eq_left (time_le u)]
    simp [coe_time]
  have := hG.indepFun_of_covariance_eq_zero hmY hmZ hcov
  exact this.comp measurable_id (measurable_pi_apply ())

lemma continuous_time : Continuous OMA.S_mo_363209.time := by
  unfold OMA.S_mo_363209.time
  fun_prop

lemma lintegral_exp_brown {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (v : ℝ≥0) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * B v ω)) ∂P = ENNReal.ofReal (Real.exp (v * c ^ 2 / 2)) := by
  have hl := hB.hasLaw_eval v
  have e1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * B v ω)) ∂P =
      ∫⁻ x, ENNReal.ofReal (Real.exp (c * x)) ∂(gaussianReal 0 v) := by
    rw [← hl.map_eq, lintegral_map _ (hm v)]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal c)
    (ae_of_all _ (fun x => (Real.exp_pos _).le))]
  congr 1
  have := mgf_gaussianReal (p := gaussianReal 0 v) (X := id) (μ := 0) (v := v) (by simp) c
  rw [mgf] at this
  simpa using this

lemma finite_part {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t => B t ω) (σ q : ℝ) (hq : 1 ≤ q) (w : ℝ) :
    ∫⁻ ω, ENNReal.ofReal ((∫ u : unitInterval,
      Real.exp (σ * (B (OMA.S_mo_363209.time u) ω - u.val * B 1 ω) + u.val * w)) ^ q) ∂P < ∞ := by
  let f : unitInterval → Ω → ℝ := fun u ω =>
    σ * (B (OMA.S_mo_363209.time u) ω - u.val * B 1 ω) + u.val * w
  have hfc : ∀ ω, Continuous (fun u => f u ω) := by
    intro ω
    have h1 : Continuous (fun u : unitInterval => B (OMA.S_mo_363209.time u) ω) :=
      (hc ω).comp continuous_time
    exact (continuous_const.mul (h1.sub (continuous_subtype_val.mul continuous_const))).add
      (continuous_subtype_val.mul continuous_const)
  have hfm : ∀ u, Measurable (f u) := fun u =>
    (measurable_const.mul ((hm _).sub (measurable_const.mul (hm 1)))).add measurable_const
  set a := q * σ with ha
  -- Jensen
  have hJ : ∀ ω, ENNReal.ofReal ((∫ u : unitInterval, Real.exp (f u ω)) ^ q) ≤
      ∫⁻ u : unitInterval, ENNReal.ofReal (Real.exp (q * f u ω)) := by
    intro ω
    have hi1 : Integrable (fun u => Real.exp (f u ω)) := cont_integrable _ (Real.continuous_exp.comp (hfc ω))
    have hi2 : Integrable (fun u => Real.exp (q * f u ω)) :=
      cont_integrable _ (Real.continuous_exp.comp (continuous_const.mul (hfc ω)))
    have hjen := (convexOn_rpow hq).map_integral_le (μ := (volume : Measure unitInterval))
      (f := fun u => Real.exp (f u ω))
      ((continuousOn_id.rpow_const (fun x _ => Or.inr (by linarith))))
      isClosed_Ici (ae_of_all _ (fun u => (Real.exp_pos _).le)) hi1 ?_
    · rw [← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ (fun u => (Real.exp_pos _).le))]
      refine ENNReal.ofReal_le_ofReal (hjen.trans (le_of_eq ?_))
      refine integral_congr_ae (ae_of_all _ (fun u => ?_))
      simp only
      rw [← Real.exp_mul, mul_comm]
    · refine hi2.congr (ae_of_all _ (fun u => ?_))
      simp only [Function.comp_apply]
      rw [← Real.exp_mul, mul_comm]
  -- uniform bound on the inner integral
  set C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (q * |w|)) *
    (ENNReal.ofReal (Real.exp (2 * a ^ 2)) + ENNReal.ofReal (Real.exp (2 * a ^ 2))) with hC
  have hinner : ∀ u : unitInterval, ∫⁻ ω, ENNReal.ofReal (Real.exp (q * f u ω)) ∂P ≤ C := by
    intro u
    have hu0 : (0:ℝ) ≤ u.val := u.property.1
    have hu1 : u.val ≤ 1 := u.property.2
    have hpt : ∀ ω, ENNReal.ofReal (Real.exp (q * f u ω)) ≤
        ENNReal.ofReal (Real.exp (q * |w|)) *
          (ENNReal.ofReal (Real.exp ((2 * a) * B (OMA.S_mo_363209.time u) ω)) +
            ENNReal.ofReal (Real.exp ((-2 * a * u.val) * B 1 ω))) := by
      intro ω
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      set X := B (OMA.S_mo_363209.time u) ω
      set Y := B 1 ω
      have e : q * f u ω = q * (u.val * w) + (a * X + (-a * u.val) * Y) := by
        simp only [f, ha]; ring
      rw [e, Real.exp_add, Real.exp_add]
      have h1 : Real.exp (q * (u.val * w)) ≤ Real.exp (q * |w|) := by
        apply Real.exp_le_exp.2
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        calc u.val * w ≤ u.val * |w| := mul_le_mul_of_nonneg_left (le_abs_self w) hu0
          _ ≤ 1 * |w| := mul_le_mul_of_nonneg_right hu1 (abs_nonneg w)
          _ = |w| := one_mul _
      have h2 : Real.exp (a * X) * Real.exp (-a * u.val * Y) ≤
          Real.exp (2 * a * X) + Real.exp (-2 * a * u.val * Y) := by
        have e1 : Real.exp (2 * a * X) = Real.exp (a * X) ^ 2 := by
          rw [← Real.exp_nat_mul]; ring_nf
        have e2 : Real.exp (-2 * a * u.val * Y) = Real.exp (-a * u.val * Y) ^ 2 := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [e1, e2]
        nlinarith [sq_nonneg (Real.exp (a * X) - Real.exp (-a * u.val * Y)),
          Real.exp_pos (a * X), Real.exp_pos (-a * u.val * Y)]
      exact mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (q * f u ω)) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (q * |w|)) *
          (ENNReal.ofReal (Real.exp ((2 * a) * B (OMA.S_mo_363209.time u) ω)) +
            ENNReal.ofReal (Real.exp ((-2 * a * u.val) * B 1 ω))) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (Real.exp (q * |w|)) *
          (∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * a) * B (OMA.S_mo_363209.time u) ω)) ∂P +
            ∫⁻ ω, ENNReal.ofReal (Real.exp ((-2 * a * u.val) * B 1 ω)) ∂P) := by
          have m1 : Measurable (fun ω =>
              ENNReal.ofReal (Real.exp ((2 * a) * B (OMA.S_mo_363209.time u) ω))) :=
            ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (hm _)))
          have m2 : Measurable (fun ω => ENNReal.ofReal (Real.exp ((-2 * a * u.val) * B 1 ω))) :=
            ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (hm _)))
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m1]
      _ ≤ C := by
          rw [lintegral_exp_brown hB hm, lintegral_exp_brown hB hm, hC]
          gcongr
          · rw [coe_time]
            have : u.val * (2 * a) ^ 2 / 2 = u.val * (2 * a ^ 2) := by ring
            rw [this]
            nlinarith [sq_nonneg a]
          · simp only [NNReal.coe_one, one_mul]
            have : (-2 * a * u.val) ^ 2 / 2 = (u.val ^ 2) * (2 * a ^ 2) := by ring
            rw [this]
            have hu2 : u.val ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg a]
  have hjoint : Measurable (Function.uncurry
      (fun (u : unitInterval) (ω : Ω) => ENNReal.ofReal (Real.exp (q * f u ω)))) := by
    have : Measurable (Function.uncurry f) := measurable_uncurry_of_continuous_of_measurable hfc hfm
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul this))
  calc ∫⁻ ω, ENNReal.ofReal ((∫ u : unitInterval, Real.exp (f u ω)) ^ q) ∂P
      ≤ ∫⁻ ω, (∫⁻ u : unitInterval, ENNReal.ofReal (Real.exp (q * f u ω))) ∂P := lintegral_mono hJ
    _ = ∫⁻ u : unitInterval, ∫⁻ ω, ENNReal.ofReal (Real.exp (q * f u ω)) ∂P :=
        (lintegral_lintegral_swap hjoint.aemeasurable).symm
    _ ≤ ∫⁻ u : unitInterval, C := lintegral_mono hinner
    _ < ∞ := by
        rw [lintegral_const, measure_univ, mul_one, hC]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)

theorem solution' : type_of% @OMA.S_mo_363209.main := by
  intro Ω _ P _ B hB hm hc σ β hs hb hb'
  set q : ℝ := 1 / (1 - β) with hqdef
  have hq : 1 ≤ q := by
    rw [hqdef, le_div_iff₀ (by linarith)]; linarith
  have hq0 : 0 ≤ q := by linarith
  let Yp : Ω → unitInterval → ℝ := fun ω u => B (OMA.S_mo_363209.time u) ω - u.val * B 1 ω
  have hYpm : Measurable Yp :=
    measurable_pi_lambda _ (fun u => (hm _).sub (measurable_const.mul (hm 1)))
  have hYpc : ∀ ω, Continuous (Yp ω) := by
    intro ω
    have h1 : Continuous (fun u : unitInterval => B (OMA.S_mo_363209.time u) ω) :=
      (hc ω).comp continuous_time
    exact h1.sub (continuous_subtype_val.mul continuous_const)
  have hformula : ∀ z, OMA.S_mo_363209.formula P B σ β z = ∫⁻ ω, Gfun σ q (Yp ω, Real.log z) ∂P := by
    intro z
    unfold OMA.S_mo_363209.formula
    refine lintegral_congr (fun ω => ?_)
    rw [Gfun_eq σ q hq0 (Yp ω) (hYpc ω)]
  have hmoment : ∀ ω, OMA.S_mo_363209.moment B σ β ω = Gfun σ q (Yp ω, σ * B 1 ω) := by
    intro ω
    unfold OMA.S_mo_363209.moment
    rw [Gfun_eq σ q hq0 (Yp ω) (hYpc ω)]
    congr 2
    refine integral_congr_ae (ae_of_all _ (fun u => ?_))
    simp only [Yp]
    congr 1
    ring
  have hFm : Measurable (fun p : Ω × ℝ => Gfun σ q (Yp p.1, p.2)) :=
    (measurable_Gfun σ q).comp ((hYpm.comp measurable_fst).prodMk measurable_snd)
  have hformula_m : Measurable (OMA.S_mo_363209.formula P B σ β) := by
    have : OMA.S_mo_363209.formula P B σ β = fun z => ∫⁻ ω, Gfun σ q (Yp ω, Real.log z) ∂P :=
      funext hformula
    rw [this]
    exact (Measurable.lintegral_prod_left' hFm).comp Real.measurable_log
  refine ⟨fun z _ => ?_, hformula_m, fun s hs => ?_⟩
  · exact finite_part hB hm hc σ q hq (Real.log z)
  have hend : Measurable (OMA.S_mo_363209.endpoint B σ) :=
    Real.measurable_exp.comp (measurable_const.mul (hm 1))
  have hE : MeasurableSet (OMA.S_mo_363209.endpoint B σ ⁻¹' s) := hend hs
  let Φ : (unitInterval → ℝ) × ℝ → ℝ≥0∞ := fun p =>
    {p : (unitInterval → ℝ) × ℝ | Real.exp (σ * p.2) ∈ s}.indicator
      (fun p => Gfun σ q (p.1, σ * p.2)) p
  have hΦ : Measurable Φ := by
    refine Measurable.indicator ?_ ?_
    · exact (measurable_Gfun σ q).comp (measurable_fst.prodMk (measurable_const.mul measurable_snd))
    · exact (Real.measurable_exp.comp (measurable_const.mul measurable_snd)) hs
  have hind := indep_bridge hB hm
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hYpm.aemeasurable (hm 1).aemeasurable).1 hind
  have : IsProbabilityMeasure (P.map Yp) := Measure.isProbabilityMeasure_map hYpm.aemeasurable
  have : IsProbabilityMeasure (P.map (B 1)) := Measure.isProbabilityMeasure_map (hm 1).aemeasurable
  have key : ∫⁻ ω, Φ (Yp ω, B 1 ω) ∂P = ∫⁻ ω, ∫⁻ ω', Φ (Yp ω', B 1 ω) ∂P ∂P := by
    calc ∫⁻ ω, Φ (Yp ω, B 1 ω) ∂P = ∫⁻ p, Φ p ∂(P.map (fun ω => (Yp ω, B 1 ω))) :=
          (lintegral_map hΦ (hYpm.prodMk (hm 1))).symm
      _ = ∫⁻ p, Φ p ∂((P.map Yp).prod (P.map (B 1))) := by rw [hmap]
      _ = ∫⁻ x, ∫⁻ y, Φ (y, x) ∂(P.map Yp) ∂(P.map (B 1)) := lintegral_prod_symm' _ hΦ
      _ = ∫⁻ ω, ∫⁻ y, Φ (y, B 1 ω) ∂(P.map Yp) ∂P :=
          lintegral_map (Measurable.lintegral_prod_left' hΦ) (hm 1)
      _ = ∫⁻ ω, ∫⁻ ω', Φ (Yp ω', B 1 ω) ∂P ∂P := by
          refine lintegral_congr (fun ω => ?_)
          exact lintegral_map (hΦ.comp (measurable_id.prodMk measurable_const)) hYpm
  rw [setLIntegral_map hs hformula_m hend, ← lintegral_indicator hE, ← lintegral_indicator hE]
  have e1 : ∀ ω, (OMA.S_mo_363209.endpoint B σ ⁻¹' s).indicator
      (OMA.S_mo_363209.moment B σ β) ω = Φ (Yp ω, B 1 ω) := by
    intro ω
    by_cases h : OMA.S_mo_363209.endpoint B σ ω ∈ s
    · rw [indicator_of_mem (show ω ∈ OMA.S_mo_363209.endpoint B σ ⁻¹' s from h)]
      simp only [Φ]
      rw [indicator_of_mem (show (Yp ω, B 1 ω) ∈ {p : (unitInterval → ℝ) × ℝ | Real.exp (σ * p.2) ∈ s} from h)]
      exact hmoment ω
    · rw [indicator_of_notMem (show ω ∉ OMA.S_mo_363209.endpoint B σ ⁻¹' s from h)]
      simp only [Φ]
      rw [indicator_of_notMem (show (Yp ω, B 1 ω) ∉ {p : (unitInterval → ℝ) × ℝ | Real.exp (σ * p.2) ∈ s} from h)]
  have e2 : ∀ ω, (OMA.S_mo_363209.endpoint B σ ⁻¹' s).indicator
      (fun ω => OMA.S_mo_363209.formula P B σ β (OMA.S_mo_363209.endpoint B σ ω)) ω =
      ∫⁻ ω', Φ (Yp ω', B 1 ω) ∂P := by
    intro ω
    by_cases h : OMA.S_mo_363209.endpoint B σ ω ∈ s
    · rw [indicator_of_mem (show ω ∈ OMA.S_mo_363209.endpoint B σ ⁻¹' s from h), hformula]
      refine lintegral_congr (fun ω' => ?_)
      simp only [Φ]
      rw [indicator_of_mem (show (Yp ω', B 1 ω) ∈ {p : (unitInterval → ℝ) × ℝ | Real.exp (σ * p.2) ∈ s} from h)]
      simp only [OMA.S_mo_363209.endpoint, Real.log_exp]
    · rw [indicator_of_notMem (show ω ∉ OMA.S_mo_363209.endpoint B σ ⁻¹' s from h)]
      have h0 : ∀ ω', Φ (Yp ω', B 1 ω) = 0 := fun ω' => by
        simp only [Φ]
        exact indicator_of_notMem (show (Yp ω', B 1 ω) ∉ {p : (unitInterval → ℝ) × ℝ | Real.exp (σ * p.2) ∈ s} from h) _
      simp [h0]
  simp_rw [e1, e2]
  exact key

end OMA.P363209

theorem OMA.solution : type_of% @OMA.S_mo_363209.main := OMA.P363209.solution'
