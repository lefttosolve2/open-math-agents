import InfoTheory.Solutions.PoissonCapacityProof.JitterMoment
import InfoTheory.Solutions.PoissonCapacityProof.PoissonJitterEntropy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Filter MeasureTheory Set

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

open InfoTheory.Problems.PoissonChannelDiscreteCapacity

private theorem sqrtCountCell_as_shift (y : ℕ) {t : ℝ}
    (ht : t ∈ Icc (2 * Real.sqrt (y : ℝ)) (2 * Real.sqrt ((y : ℝ) + 1))) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ t = 2 * Real.sqrt ((y : ℝ) + u) := by
  have hy : 0 ≤ (y : ℝ) := Nat.cast_nonneg y
  have ht₀ : 0 ≤ t := (by positivity : 0 ≤ 2 * Real.sqrt (y : ℝ)).trans ht.1
  have hlo : Real.sqrt (y : ℝ) ≤ t / 2 := by linarith [ht.1]
  have hhi : t / 2 ≤ Real.sqrt ((y : ℝ) + 1) := by linarith [ht.2]
  have h₀ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlo 2
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ t / 2) hhi 2
  rw [Real.sq_sqrt hy] at h₀
  rw [Real.sq_sqrt (by positivity : 0 ≤ (y : ℝ) + 1)] at h₁
  refine ⟨(t / 2) ^ 2 - (y : ℝ), by linarith, by linarith, ?_⟩
  rw [show (y : ℝ) + ((t / 2) ^ 2 - (y : ℝ)) = (t / 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity : 0 ≤ t / 2)]
  ring

/-- The second residual moment for a uniform draw inside the transformed count cell. -/
noncomputable def sqrtCountCellSecond (x : ℝ) (y : ℕ) : ℝ :=
  (∫ t in (2 * Real.sqrt (y : ℝ))..(2 * Real.sqrt ((y : ℝ) + 1)),
    (t - 2 * Real.sqrt x) ^ 2) / sqrtCountWidth y

theorem sqrtCountCellSecond_error {x : ℝ} (hx : 1 ≤ x) (y : ℕ) :
    let r := ((y : ℝ) - x) / Real.sqrt x
    |sqrtCountCellSecond x y - r ^ 2| ≤ (16 / Real.sqrt x) * (1 + r ^ 2 + r ^ 4) := by
  dsimp
  set a := 2 * Real.sqrt (y : ℝ)
  set b := 2 * Real.sqrt ((y : ℝ) + 1)
  set r := ((y : ℝ) - x) / Real.sqrt x
  set d := (16 / Real.sqrt x) * (1 + r ^ 2 + r ^ 4)
  let f := fun t : ℝ ↦ (t - 2 * Real.sqrt x) ^ 2
  have hw : 0 < sqrtCountWidth y := sqrtCountWidth_pos y
  have hab : b - a = sqrtCountWidth y := by unfold sqrtCountWidth; dsimp [a, b]; ring
  have hab₀ : a ≤ b := by linarith
  have hint : IntervalIntegrable f volume a b :=
    ((continuous_id.sub continuous_const).pow 2).intervalIntegrable _ _
  have hlo : ∀ t ∈ Icc a b, r ^ 2 - d ≤ f t := by
    intro t ht
    obtain ⟨u, hu₀, hu₁, rfl⟩ := sqrtCountCell_as_shift y ht
    have he := (abs_le.1 (poisson_jitter_square_error hx (Nat.cast_nonneg y) hu₀ hu₁)).1
    dsimp [f, r, d] at *
    linarith
  have hhi : ∀ t ∈ Icc a b, f t ≤ r ^ 2 + d := by
    intro t ht
    obtain ⟨u, hu₀, hu₁, rfl⟩ := sqrtCountCell_as_shift y ht
    have he := (abs_le.1 (poisson_jitter_square_error hx (Nat.cast_nonneg y) hu₀ hu₁)).2
    dsimp [f, r, d] at *
    linarith
  have hl := intervalIntegral.integral_mono_on hab₀
    (continuous_const.intervalIntegrable a b) hint hlo
  have hu := intervalIntegral.integral_mono_on hab₀ hint
    (continuous_const.intervalIntegrable a b) hhi
  rw [intervalIntegral.integral_const, hab, smul_eq_mul] at hl hu
  change |(∫ t in a..b, f t) / sqrtCountWidth y - r ^ 2| ≤ d
  have hl' : r ^ 2 - d ≤ (∫ t in a..b, f t) / sqrtCountWidth y :=
    (le_div_iff₀ hw).2 (by simpa only [mul_comm] using hl)
  have hu' : (∫ t in a..b, f t) / sqrtCountWidth y ≤ r ^ 2 + d :=
    (div_le_iff₀ hw).2 (by simpa only [mul_comm] using hu)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem poisson_cellSecond_error {x : ℝ} (hx : 1 ≤ x) :
    Summable (fun y ↦ poissonTrans 0 x y * sqrtCountCellSecond x y) ∧
      |(∑' y, poissonTrans 0 x y * sqrtCountCellSecond x y) - 1| ≤ 96 / Real.sqrt x := by
  have h : 0 ≤ x := by linarith
  exact sqrt_weighted_second_error hx (poisson_nonneg h) (poisson_hasSum_one h)
    (poisson_hasSum_variance h) (poisson_hasSum_fourthCentral h) _ (sqrtCountCellSecond_error hx)

theorem poisson_cellSecond_tendsto :
    Tendsto (fun x : ℝ ↦ ∑' y : ℕ, poissonTrans 0 x y * sqrtCountCellSecond x y)
      atTop (nhds 1) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hl := Real.tendsto_sqrt_atTop.eventually_gt_atTop (96 / ε)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hl] with x hx h
  rw [Real.dist_eq]
  exact (poisson_cellSecond_error hx).2.trans_lt
    ((div_lt_iff₀ (Real.sqrt_pos.2 (by linarith))).2
      (by simpa [mul_comm] using (div_lt_iff₀ hε).1 h))

/-- A scalar KL summand with its linear correction controls the Hellinger summand. -/
theorem sqrt_sq_sub_le_relativeEntropy_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 ≤ p * (Real.log p - Real.log q) + q - p := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa using (Real.sq_sqrt hq.le).le
  set a := Real.sqrt p
  set b := Real.sqrt q
  have ha : 0 < a := Real.sqrt_pos.2 hp
  have hb : 0 < b := Real.sqrt_pos.2 hq
  have haa : a ^ 2 = p := Real.sq_sqrt hp.le
  have hbb : b ^ 2 = q := Real.sq_sqrt hq.le
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  change Real.log (Real.sqrt q) - Real.log (Real.sqrt p) ≤ b / a - 1 at hlog
  rw [Real.log_sqrt hq.le, Real.log_sqrt hp.le] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * p by positivity)
  have hprod : p * (b / a) = a * b := by
    rw [← mul_div_assoc]
    apply (div_eq_iff ha.ne').2
    rw [← haa]
    ring
  have hmul' : p * (Real.log q - Real.log p) ≤ 2 * (a * b - p) := by
    calc
      _ = (2 * p) * (Real.log q / 2 - Real.log p / 2) := by ring
      _ ≤ (2 * p) * (b / a - 1) := hmul
      _ = _ := by rw [mul_sub, mul_assoc, hprod]; ring
  change (a - b) ^ 2 ≤ _
  nlinarith only [haa, hbb, hmul']

/-- A pointwise inequality that gives an L¹ bound from relative entropy after
integration. The parameter permits a limit argument without choosing a minimizer. -/
theorem abs_sub_le_relativeEntropy_term {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (hc : 0 < c) :
    |p - q| ≤ c * (p * (Real.log p - Real.log q) + q - p) + (p + q) / (2 * c) := by
  set a := Real.sqrt p
  set b := Real.sqrt q
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have haa : a ^ 2 = p := Real.sq_sqrt hp
  have hbb : b ^ 2 = q := Real.sq_sqrt hq.le
  have hab : |p - q| = |a - b| * (a + b) := by
    rw [← haa, ← hbb, show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring,
      abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hyoung : |a - b| * (a + b) ≤ c * (a - b) ^ 2 + (a + b) ^ 2 / (4 * c) := by
    have hsq := sq_nonneg (2 * c * |a - b| - (a + b))
    have h := div_nonneg hsq (show 0 ≤ 4 * c by positivity)
    have heq : (2 * c * |a - b| - (a + b)) ^ 2 / (4 * c) =
        c * (a - b) ^ 2 + (a + b) ^ 2 / (4 * c) - |a - b| * (a + b) := by
      rw [← sq_abs (a - b)]
      field_simp
      ring
    linarith only [heq, h]
  have hsum : (a + b) ^ 2 / (4 * c) ≤ (p + q) / (2 * c) := by
    have h := sq_nonneg (a - b)
    rw [show (p + q) / (2 * c) = (2 * (p + q)) / (4 * c) by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [h, haa, hbb]
  have hs := sqrt_sq_sub_le_relativeEntropy_term hp hq
  rw [hab]
  exact hyoung.trans (add_le_add (mul_le_mul_of_nonneg_left hs hc.le) hsum)

/-- Relative entropy controls the L¹ distance of two normalized densities. -/
theorem integral_abs_sub_le_relativeEntropy {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 < q a)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp_sum : (∫ a, p a ∂μ) = 1) (hq_sum : (∫ a, q a ∂μ) = 1)
    (hkl : Integrable (fun a ↦ p a * (Real.log (p a) - Real.log (q a)) - p a + q a) μ)
    {c : ℝ} (hc : 0 < c) :
    (∫ a, |p a - q a| ∂μ) ≤
      c * (∫ a, p a * (Real.log (p a) - Real.log (q a)) - p a + q a ∂μ) + 1 / c := by
  let d := fun a ↦ p a * (Real.log (p a) - Real.log (q a)) - p a + q a
  let r := fun a ↦ (p a + q a) / (2 * c)
  have hr : Integrable r μ := (hp_int.add hq_int).div_const _
  have h : ∀ a, |p a - q a| ≤ c * d a + r a := by
    intro a
    have heq : d a = p a * (Real.log (p a) - Real.log (q a)) + q a - p a := by dsimp [d]; ring
    rw [heq]
    exact abs_sub_le_relativeEntropy_term (hp a) (hq a) hc
  have hr_eq : (∫ a, r a ∂μ) = 1 / c := by
    change (∫ a, (p + q) a / (2 * c) ∂μ) = _
    rw [integral_div]
    simp only [Pi.add_apply]
    rw [integral_add hp_int hq_int, hp_sum, hq_sum]
    ring
  calc
    _ ≤ ∫ a, c * d a + r a ∂μ :=
      integral_mono (hp_int.sub hq_int).abs ((hkl.const_mul c).add hr) h
    _ = _ := by
      simpa only [Pi.add_apply, integral_const_mul, hr_eq] using
        integral_add (hkl.const_mul c) hr

theorem poisson_jitterDensity_second_integral {x : ℝ} (hx : 1 ≤ x) :
    let f := fun t : ℝ ↦ jitterDensity (poissonTrans 0 x) t * (t - 2 * Real.sqrt x) ^ 2
    Integrable f ∧ (∫ t, f t) = ∑' y, poissonTrans 0 x y * sqrtCountCellSecond x y := by
  dsimp
  let p := poissonTrans 0 x
  let g := fun t : ℝ ↦ (t - 2 * Real.sqrt x) ^ 2
  let f := fun t : ℝ ↦ jitterDensity p t * g t
  have hx₀ : 0 ≤ x := by linarith
  have hg : Continuous g := (continuous_id.sub continuous_const).pow 2
  have hint (y : ℕ) : IntegrableOn f (jitterCell y) := by
    have hcg : Continuous (fun t ↦ (p y / jitterWidth y) * g t) := continuous_const.mul hg
    apply (hcg.integrableOn_Icc.mono_set Ico_subset_Icc_self).congr_fun _ (measurableSet_jitterCell y)
    intro t ht
    dsimp [f]
    rw [jitterDensity_eq_on p ht]
  have hcell (y : ℕ) : (∫ t in jitterCell y, f t) = p y * sqrtCountCellSecond x y := by
    have hab : 2 * Real.sqrt (y : ℝ) ≤ 2 * Real.sqrt ((y : ℝ) + 1) := by
      gcongr
      linarith
    calc
      _ = ∫ t in jitterCell y, (p y / jitterWidth y) * g t := by
        apply setIntegral_congr_fun (measurableSet_jitterCell y)
        intro t ht
        dsimp [f]
        rw [jitterDensity_eq_on p ht]
      _ = _ := by
        rw [integral_const_mul, jitterCell, integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hab, jitterWidth_eq_sqrtCountWidth]
        unfold sqrtCountCellSecond
        dsimp [g]
        ring
  have hnorm (y : ℕ) : (∫ t in jitterCell y, ‖f t‖) = p y * sqrtCountCellSecond x y := by
    rw [← hcell y]
    apply setIntegral_congr_fun (measurableSet_jitterCell y)
    intro t _
    change ‖f t‖ = f t
    exact Real.norm_of_nonneg
      (mul_nonneg (jitterDensity_nonneg (poisson_nonneg hx₀) t) (sq_nonneg _))
  have hzero (t : ℝ) (ht : t < 0) : f t = 0 := by
    dsimp [f]
    rw [jitterDensity_eq_zero p ht, zero_mul]
  have hsum : Summable (fun y ↦ ∫ t in jitterCell y, ‖f t‖) := by
    simpa only [hnorm] using (poisson_cellSecond_error hx).1
  have hr := integrate_eq_tsum_jitterCell hzero hint hsum
  exact ⟨hr.1, by simpa only [hcell] using hr.2.tsum_eq.symm⟩

theorem poisson_jitterDensity_second_tendsto :
    Tendsto (fun x : ℝ ↦ ∫ t, jitterDensity (poissonTrans 0 x) t * (t - 2 * Real.sqrt x) ^ 2)
      atTop (nhds 1) := by
  apply poisson_cellSecond_tendsto.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (poisson_jitterDensity_second_integral hx).2.symm


/-- The centered variance-one comparison Gaussian for the jittered Poisson output. -/
noncomputable def poissonJitterGaussian (x : ℝ) : ℝ → ℝ :=
  ProbabilityTheory.gaussianPDFReal (2 * Real.sqrt x) 1

/-- Relative entropy between the jittered Poisson output and its comparison Gaussian. -/
noncomputable def poissonJitterRelativeEntropy (x : ℝ) : ℝ :=
  ∫ t, jitterDensity (poissonTrans 0 x) t *
    (Real.log (jitterDensity (poissonTrans 0 x) t) - Real.log (poissonJitterGaussian x t)) -
      jitterDensity (poissonTrans 0 x) t + poissonJitterGaussian x t

theorem poisson_jitterDensity_relativeEntropy_integrable_eq {x : ℝ} (hx : 1 ≤ x) :
    let p := jitterDensity (poissonTrans 0 x)
    let q := poissonJitterGaussian x
    Integrable (fun t ↦ p t * (Real.log (p t) - Real.log (q t)) - p t + q t) ∧
      poissonJitterRelativeEntropy x = Real.log (Real.sqrt (2 * Real.pi)) +
        (∫ t, p t * (t - 2 * Real.sqrt x) ^ 2) / 2 - poissonJitterEntropy x := by
  have hx₀ : 0 ≤ x := by linarith
  have hE := poisson_entropy_nats_hasSum_of_nonneg hx₀
  have h := jitterDensity_relativeEntropy_gaussian (poisson_hasSum_one hx₀)
    hE.summable (poisson_log_jitterWidth_summable hx₀) (2 * Real.sqrt x)
    (poisson_jitterDensity_second_integral hx).1
  exact ⟨h.1, by simpa only [poissonJitterRelativeEntropy, poissonJitterGaussian,
    poissonJitterEntropy, hE.tsum_eq] using h.2⟩

theorem poisson_jitterDensity_relativeEntropy_tendsto :
    Tendsto poissonJitterRelativeEntropy atTop (nhds 0) := by
  have h := ((poisson_jitterDensity_second_tendsto.div_const 2).const_add
    (Real.log (Real.sqrt (2 * Real.pi)))).sub poisson_jitter_entropy_tendsto
  have hzero : Real.log (Real.sqrt (2 * Real.pi)) + 1 / 2 -
      (Real.log (2 * Real.pi) + 1) / 2 = 0 := by
    rw [Real.log_sqrt (by positivity)]
    ring
  rw [hzero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (poisson_jitterDensity_relativeEntropy_integrable_eq hx).2.symm

/-- The transformed Poisson output approaches its centered unit Gaussian in L¹
as the intensity tends to infinity. -/
theorem poisson_jitterDensity_gaussian_tendsto :
    Tendsto (fun x : ℝ ↦ ∫ t, |jitterDensity (poissonTrans 0 x) t -
      poissonJitterGaussian x t|) atTop (nhds 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let c := 2 / ε
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : 1 / c = ε / 2 := by dsimp [c]; field_simp
  have hδ : 0 < ε / (2 * c) := by positivity
  have hrel := Metric.tendsto_nhds.1 poisson_jitterDensity_relativeEntropy_tendsto _ hδ
  filter_upwards [eventually_ge_atTop (1 : ℝ), hrel] with x hx hh
  have hx₀ : 0 ≤ x := by linarith
  let p := jitterDensity (poissonTrans 0 x)
  let q := poissonJitterGaussian x
  have hp := jitterDensity_integrable_integral (poisson_hasSum_one hx₀).summable
  have hL := integral_abs_sub_le_relativeEntropy (jitterDensity_nonneg (poisson_nonneg hx₀))
    (fun t ↦ ProbabilityTheory.gaussianPDFReal_pos (2 * Real.sqrt x) 1 t one_ne_zero)
    hp.1 (ProbabilityTheory.integrable_gaussianPDFReal _ _)
    (jitterDensity_integral_one (poisson_hasSum_one hx₀))
    (ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero)
    (poisson_jitterDensity_relativeEntropy_integrable_eq hx).1 hc
  change dist (∫ t, |p t - q t|) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun t ↦ abs_nonneg (p t - q t))]
  rw [Real.dist_eq, sub_zero] at hh
  have hh' : c * poissonJitterRelativeEntropy x < ε / 2 := by
    have ht : poissonJitterRelativeEntropy x < ε / (2 * c) := (le_abs_self _).trans_lt hh
    have he := mul_lt_mul_of_pos_left ht hc
    convert he using 1
    field_simp
  calc
    _ ≤ c * poissonJitterRelativeEntropy x + 1 / c := hL
    _ < ε := by rw [hc']; linarith

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
