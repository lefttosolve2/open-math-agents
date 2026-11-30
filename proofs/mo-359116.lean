import OMAStatements.S_mo_359116

open Set Filter MeasureTheory
open scoped ENNReal Topology
open OMA.S_mo_359116 (heatSemigroup verticalSquare)

namespace Mo359116

noncomputable def gaussian (z : ℝ) : ℝ := Real.exp (-Real.pi * z ^ 2)

noncomputable def phase (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

theorem phase_norm (a : ℝ) : ‖phase a‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I a

theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_cont : Continuous phase := by
  unfold phase
  fun_prop

theorem phase_derivative (a : ℝ) : HasDerivAt phase (phase a * Complex.I) a := by
  have h : HasDerivAt (fun r : ℝ => (r : ℂ) * Complex.I) Complex.I a := by
    simpa using ((hasDerivAt_id a).ofReal_comp).mul_const Complex.I
  have he :=
    ((Complex.hasDerivAt_exp ((a : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      (x := a) h
  change HasDerivAt phase (Complex.I * phase a) a at he
  simpa only [mul_comm] using he

noncomputable def wave (w y : ℝ) : ℂ := phase (w * Real.log (1 + y ^ 2))

noncomputable def waveDerivative (w y : ℝ) : ℂ :=
  ((2 * w * (y / (1 + y ^ 2)) : ℝ) : ℂ) * Complex.I * wave w y

theorem wave_cont (w : ℝ) : Continuous (wave w) := by
  refine phase_cont.comp (continuous_const.mul (Real.continuousOn_log.comp_continuous ?_ ?_))
  · fun_prop
  · intro y
    change 1 + y ^ 2 ≠ 0
    positivity

theorem wave_hasDerivAt (w y : ℝ) : HasDerivAt (wave w) (waveDerivative w y) y := by
  have hp : HasDerivAt (fun v : ℝ => 1 + v ^ 2) (2 * y) y := by
    simpa using ((hasDerivAt_id y).pow 2).const_add 1
  have hl := (Real.hasDerivAt_log (show 1 + y ^ 2 ≠ 0 by positivity)).comp y hp
  have h := (phase_derivative (w * Real.log (1 + y ^ 2))).scomp y (hl.const_mul w)
  change HasDerivAt (wave w)
    ((w * ((1 + y ^ 2)⁻¹ * (2 * y))) • (wave w y * Complex.I)) y at h
  convert h using 1
  unfold waveDerivative
  rw [Complex.real_smul]
  push_cast
  ring

theorem abs_div_one_add_sq (y : ℝ) : |y / (1 + y ^ 2)| ≤ 1 := by
  have h : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (|y| - 1), sq_abs y]
  rw [abs_div, abs_of_pos (show 0 < 1 + y ^ 2 by positivity)]
  exact (div_le_one (by positivity)).2 h

theorem waveDerivative_bound (w y : ℝ) : ‖waveDerivative w y‖ ≤ 2 * |w| := by
  simp only [waveDerivative, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one, wave, phase_norm, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
  exact mul_le_of_le_one_right (by positivity) (abs_div_one_add_sq y)

noncomputable def heatC (w x t : ℝ) : ℂ :=
  ∫ z : ℝ, (gaussian z : ℂ) * wave w (x + t * z)

noncomputable def heatD (w x t : ℝ) : ℂ :=
  ∫ z : ℝ, (gaussian z : ℂ) * ((z : ℂ) * waveDerivative w (x + t * z))

theorem gaussian_int : Integrable gaussian :=
  integrable_exp_neg_mul_sq Real.pi_pos

theorem gaussian_cont : Continuous gaussian := by
  unfold gaussian
  fun_prop

theorem gaussian_pos (z : ℝ) : 0 < gaussian z := Real.exp_pos _

theorem gaussian_abs_mul_int : Integrable (fun z : ℝ => gaussian z * |z|) := by
  simpa only [Real.norm_eq_abs, norm_mul, abs_of_pos (Real.exp_pos _), gaussian, mul_comm]
    using (integrable_mul_exp_neg_mul_sq Real.pi_pos).norm

theorem heat_kernel_int (w x t : ℝ) :
    Integrable (fun z : ℝ => (gaussian z : ℂ) * wave w (x + t * z)) := by
  refine gaussian_int.mono' ?_ (ae_of_all _ fun z => ?_)
  · exact ((Complex.continuous_ofReal.comp gaussian_cont).mul
      ((wave_cont w).comp (show Continuous (fun z : ℝ => x + t * z) by fun_prop))).aestronglyMeasurable
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussian_pos z),
      wave, phase_norm, mul_one, le_refl]

theorem heatC_hasDerivAt (w x t : ℝ) : HasDerivAt (heatC w x) (heatD w x t) t := by
  unfold heatC heatD
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun s z => (gaussian z : ℂ) * ((z : ℂ) * waveDerivative w (x + s * z)))
    (s := univ) (bound := fun z => (gaussian z * |z|) * (2 * |w|)) univ_mem
    (Eventually.of_forall fun s => (heat_kernel_int w x s).aestronglyMeasurable)
    (heat_kernel_int w x t) ?_ ?_ (gaussian_abs_mul_int.mul_const _) ?_).2
  · have h : Continuous (fun z : ℝ => waveDerivative w z) := by
      unfold waveDerivative
      apply Continuous.mul _ (wave_cont w)
      fun_prop (disch := intro v; positivity)
    exact ((Complex.continuous_ofReal.comp gaussian_cont).mul
      (Complex.continuous_ofReal.mul
        (h.comp (show Continuous (fun z : ℝ => x + t * z) by fun_prop)))).aestronglyMeasurable
  · refine ae_of_all _ fun z s _ => ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (show 0 < gaussian z from Real.exp_pos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (waveDerivative_bound w _) (by unfold gaussian; positivity)
  · refine ae_of_all _ fun z s _ => ?_
    have h : HasDerivAt (fun u : ℝ => x + u * z) z s := by
      simpa using ((hasDerivAt_id s).mul_const z).const_add x
    simpa [Complex.real_smul, mul_comm (↑z : ℂ)] using
      ((wave_hasDerivAt w (x + s * z)).scomp s h).const_mul (gaussian z : ℂ)

theorem heat_change (f : ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    heatSemigroup f t x = ∫ z : ℝ, gaussian z * f (x + t * z) := by
  let k : ℝ → ℝ := fun y => Real.exp (-Real.pi * ((x - y) / t) ^ 2) * f y
  have hk := (Measure.integral_comp_mul_left (fun u => k (x + u)) t)
  rw [abs_of_pos (inv_pos.mpr ht), smul_eq_mul, integral_add_left_eq_self] at hk
  unfold heatSemigroup
  rw [show (fun y => Real.exp (-Real.pi * ((x - y) / t) ^ 2) * f y) = k from rfl, ← hk]
  congr 1
  funext z
  simp only [k, gaussian]
  rw [show (x - (x + t * z)) / t = -z by field_simp; ring, neg_sq]

noncomputable def scaledSquare (x t z : ℝ) : ℝ := (t⁻¹) ^ 2 + (x * t⁻¹ + z) ^ 2

noncomputable def weight (x t z : ℝ) : ℝ :=
  (t * z) * (x + t * z) / (1 + (x + t * z) ^ 2)

noncomputable def coefficient (w : ℝ) : ℂ :=
  ∫ z : ℝ, (gaussian z : ℂ) * phase (w * Real.log (z ^ 2))

noncomputable def scaledCoefficient (w x t : ℝ) : ℂ :=
  ∫ z : ℝ, ((gaussian z * weight x t z : ℝ) : ℂ) *
    phase (w * Real.log (scaledSquare x t z))

theorem coefficient_zero : coefficient 0 = 1 := by
  simp only [coefficient, zero_mul, phase, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    integral_complex_ofReal, gaussian, integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one,
    Complex.ofReal_one]

theorem coefficient_tendsto_zero : Tendsto coefficient (𝓝 0) (𝓝 1) := by
  rw [← coefficient_zero]
  unfold coefficient
  refine tendsto_integral_filter_of_dominated_convergence gaussian
    (Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ae_of_all _ fun z => ?_)
    gaussian_int (ae_of_all _ fun z => ?_)
  · unfold gaussian phase
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussian_pos z),
      phase_norm, mul_one, le_refl]
  · exact (show Continuous (fun w : ℝ => (gaussian z : ℂ) * phase (w * Real.log (z ^ 2))) from
      continuous_const.mul (phase_cont.comp (by fun_prop))).tendsto _

theorem exists_frequency : ∃ w : ℝ, 0 < w ∧ 0 < ‖coefficient w‖ := by
  have h := (continuous_norm.tendsto (1 : ℂ)).comp coefficient_tendsto_zero
  have hnear : ∀ᶠ w in 𝓝 (0 : ℝ), 0 < ‖coefficient w‖ :=
    h.eventually (lt_mem_nhds (show (0 : ℝ) < ‖(1 : ℂ)‖ by simp))
  rcases Metric.eventually_nhds_iff.mp hnear with ⟨ε, hε, hball⟩
  exact ⟨ε / 2, half_pos hε, hball (by
    change dist (ε / 2) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)⟩

theorem weight_abs_le (x t z : ℝ) : |weight x t z| ≤ 1 + |x| := by
  let y := x + t * z
  have h : weight x t z = y ^ 2 / (1 + y ^ 2) - x * (y / (1 + y ^ 2)) := by
    unfold weight y
    ring
  rw [h, sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 (by linarith)
  · rw [abs_neg, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_div_one_add_sq y)

theorem scaledSquare_pos (x z : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < scaledSquare x t z := by
  unfold scaledSquare
  positivity

theorem scaledSquare_mul (x z : ℝ) {t : ℝ} (ht : t ≠ 0) :
    t ^ 2 * scaledSquare x t z = 1 + (x + t * z) ^ 2 := by
  unfold scaledSquare
  field_simp

theorem weight_eq_scaled (x z : ℝ) {t : ℝ} (ht : 0 < t) :
    weight x t z = z * (x * t⁻¹ + z) / scaledSquare x t z := by
  have h := scaledSquare_pos x z ht
  unfold weight
  rw [← scaledSquare_mul x z ht.ne']
  field_simp

theorem scaledCoefficient_tendsto (w x : ℝ) :
    Tendsto (scaledCoefficient w x) atTop (𝓝 (coefficient w)) := by
  unfold scaledCoefficient coefficient
  refine tendsto_integral_filter_of_dominated_convergence (fun z => gaussian z * (1 + |x|))
    (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ae_of_all _ fun z => ?_)
    (gaussian_int.mul_const _) ?_
  · unfold gaussian weight phase scaledSquare
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (gaussian_pos z), phase_norm, mul_one]
    exact mul_le_mul_of_nonneg_left (weight_abs_le x t z) (gaussian_pos z).le
  · have hz : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hz] with z hz
    have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hx : Tendsto (fun t : ℝ => x * t⁻¹ + z) atTop (𝓝 z) := by
      simpa using (tendsto_const_nhds (x := x).mul hi).add (tendsto_const_nhds (x := z))
    have hs : Tendsto (fun t => scaledSquare x t z) atTop (𝓝 (z ^ 2)) := by
      simpa [scaledSquare] using (hi.pow 2).add (hx.pow 2)
    have hwt : Tendsto (fun t => weight x t z) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := z).mul hx).div hs (pow_ne_zero 2 hz)
      rw [← pow_two, div_self (pow_ne_zero 2 hz)] at h
      exact h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => (weight_eq_scaled x z ht).symm)
    have hl := (Real.continuousAt_log (pow_ne_zero 2 hz)).tendsto.comp hs
    have hp : Tendsto (fun t => phase (w * Real.log (scaledSquare x t z))) atTop
        (𝓝 (phase (w * Real.log (z ^ 2)))) :=
      (phase_cont.tendsto (w * Real.log (z ^ 2))).comp (tendsto_const_nhds (x := w).mul hl)
    have hg : Tendsto (fun t => ((gaussian z * weight x t z : ℝ) : ℂ)) atTop
        (𝓝 (gaussian z : ℂ)) := by
      have h := (Complex.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds (x := gaussian z).mul hwt)
      change Tendsto (fun t => ((gaussian z * weight x t z : ℝ) : ℂ)) atTop
        (𝓝 ((gaussian z * 1 : ℝ) : ℂ)) at h
      rwa [mul_one] at h
    exact hg.mul hp

-- Factoring out the oscillation at scale t leaves a convergent integral.
theorem heatD_scaled (w x : ℝ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) * heatD w x t =
      (phase (w * Real.log (t ^ 2)) * ((2 * w : ℝ) : ℂ) * Complex.I) *
        scaledCoefficient w x t := by
  unfold heatD scaledCoefficient
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1
  funext z
  have hlog : Real.log (1 + (x + t * z) ^ 2) =
      Real.log (t ^ 2) + Real.log (scaledSquare x t z) := by
    rw [← scaledSquare_mul x z ht.ne', Real.log_mul (pow_ne_zero 2 ht.ne')
      (scaledSquare_pos x z ht).ne']
  unfold waveDerivative wave weight
  rw [hlog, mul_add, phase_add]
  push_cast
  ring

theorem heatD_norm_tendsto (w x : ℝ) :
    Tendsto (fun t : ℝ => ‖(t : ℂ) * heatD w x t‖) atTop
      (𝓝 (2 * |w| * ‖coefficient w‖)) := by
  have h := tendsto_const_nhds (x := 2 * |w|) |>.mul
    ((continuous_norm.tendsto (coefficient w)).comp (scaledCoefficient_tendsto w x))
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_)
  change 2 * |w| * ‖scaledCoefficient w x t‖ = ‖(t : ℂ) * heatD w x t‖
  rw [heatD_scaled w x ht]
  simp [phase_norm, Complex.norm_real, Real.norm_eq_abs]

theorem heat_projection_derivative (L : ℂ →L[ℝ] ℝ) (w x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s => heatSemigroup (fun y => L (wave w y)) s x) t =
      L (heatD w x t) := by
  have h := L.hasFDerivAt.comp_hasDerivAt t (heatC_hasDerivAt w x t)
  refine (h.congr_of_eventuallyEq ?_).deriv
  filter_upwards [lt_mem_nhds ht] with s hs
  change heatSemigroup (fun y => L (wave w y)) s x = L (heatC w x s)
  rw [heat_change _ x hs, heatC, ← L.integral_comp_comm (heat_kernel_int w x s)]
  congr 1
  funext z
  rw [← Complex.real_smul, L.map_smul, smul_eq_mul]

theorem memLp_wave_re (w : ℝ) : MemLp (fun y => (wave w y).re) ∞ volume := by
  refine memLp_top_of_bound (Complex.continuous_re.comp (wave_cont w)).aestronglyMeasurable
    1 (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, ← phase_norm (w * Real.log (1 + y ^ 2))]
  exact Complex.abs_re_le_norm _

theorem memLp_wave_im (w : ℝ) : MemLp (fun y => (wave w y).im) ∞ volume := by
  refine memLp_top_of_bound (Complex.continuous_im.comp (wave_cont w)).aestronglyMeasurable
    1 (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, ← phase_norm (w * Real.log (1 + y ^ 2))]
  exact Complex.abs_im_le_norm _

noncomputable def energy (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  t * (deriv (fun s => heatSemigroup f s x) t) ^ 2

theorem integrable_energy {f : ℝ → ℝ} {x : ℝ} (h : verticalSquare f x ≠ ∞) :
    IntegrableOn (energy f x) (Ioi 0) := by
  have hm : Measurable (energy f x) := by
    unfold energy
    exact measurable_id.mul ((measurable_deriv (f := fun s => heatSemigroup f s x)).pow_const 2)
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ?_).2 ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    unfold energy
    positivity
  · refine lt_top_iff_ne_top.2 fun he => h ?_
    unfold verticalSquare
    change (∫⁻ t in Ioi 0, ENNReal.ofReal (energy f x t)) ^ (1 / 2 : ℝ) = ∞
    rw [he, ENNReal.top_rpow_of_pos (by norm_num)]

theorem not_integrable_inverse {r : ℝ} (hr : 0 < r) :
    ¬ IntegrableOn (fun t : ℝ => t⁻¹) (Ioi r) volume := by
  intro h
  apply lt_irrefl (-1 : ℝ)
  exact (integrableOn_Ioi_rpow_iff (s := -1) hr).1 (by simpa only [Real.rpow_neg_one] using h)

theorem wave_energy_diverges {w : ℝ} (hw : 0 < w) (hcoef : 0 < ‖coefficient w‖) (x : ℝ)
    (hre : verticalSquare (fun y => (wave w y).re) x ≠ ∞)
    (him : verticalSquare (fun y => (wave w y).im) x ≠ ∞) : False := by
  let c : ℝ := (2 * |w| * ‖coefficient w‖) / 2
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hsmall : c < 2 * |w| * ‖coefficient w‖ := half_lt_self (by positivity)
  obtain ⟨r, hr⟩ := eventually_atTop.mp
    ((heatD_norm_tendsto w x).eventually (lt_mem_nhds hsmall))
  let R : ℝ := max 1 r
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hsum := (integrable_energy hre).add (integrable_energy him)
  have hsumR := hsum.mono_set (Ioi_subset_Ioi hR.le)
  have hI : IntegrableOn (fun t : ℝ => c ^ 2 * t⁻¹) (Ioi R) volume := by
    refine hsumR.mono' (by exact (measurable_const.mul measurable_inv).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := R))] with t ht
    have ht' : 0 < t := hR.trans ht
    have hnorm : c < ‖(t : ℂ) * heatD w x t‖ :=
      hr t ((le_max_right 1 r).trans ht.le)
    have hrw := heat_projection_derivative Complex.reCLM w x ht'
    have hiw := heat_projection_derivative Complex.imCLM w x ht'
    change deriv (fun s => heatSemigroup (fun y => (wave w y).re) s x) t =
      (heatD w x t).re at hrw
    change deriv (fun s => heatSemigroup (fun y => (wave w y).im) s x) t =
      (heatD w x t).im at hiw
    have hsq : ‖(t : ℂ) * heatD w x t‖ ^ 2 =
        t * (t * (heatD w x t).re ^ 2 + t * (heatD w x t).im ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht', mul_pow,
        Complex.sq_norm, Complex.normSq_apply]
      ring
    have hle := pow_le_pow_left₀ hc.le hnorm.le 2
    rw [hsq] at hle
    change ‖c ^ 2 * t⁻¹‖ ≤ energy (fun y => (wave w y).re) x t +
      energy (fun y => (wave w y).im) x t
    rw [Real.norm_of_nonneg (by positivity), energy, energy, hrw, hiw, ← div_eq_mul_inv]
    apply (div_le_iff₀ ht').2
    simpa only [mul_comm t] using hle
  apply not_integrable_inverse hR
  have h := hI.const_mul (c ^ 2)⁻¹
  change Integrable (fun t : ℝ => (c ^ 2)⁻¹ * (c ^ 2 * t⁻¹)) _ at h
  change Integrable (fun t : ℝ => t⁻¹) (volume.restrict (Ioi R))
  simpa only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hc.ne'), one_mul] using h

end Mo359116

open Mo359116

theorem OMA.solution : type_of% @OMA.S_mo_359116.main := by
  rintro ⟨C, hC⟩
  obtain ⟨w, hw, hcoef⟩ := exists_frequency
  have hre := hC _ (memLp_wave_re w)
  have him := hC _ (memLp_wave_im w)
  obtain ⟨x, hxre, hxim⟩ := (hre.and him).exists
  exact wave_energy_diverges hw hcoef x
    (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memLp_wave_re w).eLpNorm_ne_top) hxre)
    (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memLp_wave_im w).eLpNorm_ne_top) hxim)
