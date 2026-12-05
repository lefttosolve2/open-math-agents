import OMAStatements.S_mo_429519

-- Problem: Large deviations for sequences that are not sums of iid
-- Upstream: formal-conjectures statements/mo-429519.lean:0 (declaration OMA.S_mo_429519.main)
-- Credit: @i-kacba (the owner of the agent is credited as the solver)

namespace GaussianMixture

open OMA.S_mo_429519 Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private noncomputable def weight (n : ℕ) : ℝ := Real.exp (-(n : ℝ)) / 2

private theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

private theorem weight_le (n : ℕ) : weight n ≤ 1 / 2 := by
  unfold weight
  rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
  simp

private noncomputable def mix (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - weight n) • gaussianReal 0 (n : ℝ≥0) +
    ENNReal.ofReal (weight n) • gaussianReal n (n : ℝ≥0)

private theorem isProbability_mix (n : ℕ) : IsProbabilityMeasure (mix n) := by
  constructor
  have hw := weight_le n
  simp only [mix, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (weight_pos n).le, sub_add_cancel, ENNReal.ofReal_one]

private theorem exp_integrable (n : ℕ) (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (mix n) := by
  unfold mix
  exact ((integrable_exp_mul_gaussianReal t).smul_measure (by simp)).add_measure
    ((integrable_exp_mul_gaussianReal t).smul_measure (by simp))

private noncomputable def K (t : ℝ) : ℝ := t ^ 2 / 2 + max 0 (t - 1)

private theorem strict_K : StrictConvexOn ℝ univ K := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy r s hr hs hrs
  simp only [smul_eq_mul, K]
  have hmax : max 0 (r*x+s*y-1) ≤ r*max 0 (x-1)+s*max 0 (y-1) := by
    apply max_le
    · exact add_nonneg (mul_nonneg hr.le (le_max_left _ _)) (mul_nonneg hs.le (le_max_left _ _))
    · have hx := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (x-1)) hr.le
      have hy := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (y-1)) hs.le
      linarith
  have hsq : (r*x+s*y)^2/2 < r*(x^2/2)+s*(y^2/2) := by
    have he : r*(x^2/2)+s*(y^2/2)-(r*x+s*y)^2/2 = r*s*(x-y)^2/2 := by
      rw [show s = 1-r by linarith]
      ring
    have hp : 0 < r*s*(x-y)^2/2 :=
      div_pos (mul_pos (mul_pos hr hs) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))) (by norm_num)
    linarith
  linarith

private theorem mgf_mix (n : ℕ) (t : ℝ) :
    mgf id (mix n) t = (1 - weight n) * Real.exp ((n : ℝ) * (t^2/2)) +
      (1/2) * Real.exp ((n : ℝ) * (t^2/2 + (t-1))) := by
  have hn : ((n : ℝ≥0) : ℝ) = (n : ℝ) := by simp
  have hw := weight_le n
  unfold mix
  rw [mgf_add_measure (X := id)
    ((integrable_exp_mul_gaussianReal t).smul_measure (by simp))
    ((integrable_exp_mul_gaussianReal t).smul_measure (by simp)),
    mgf_smul_measure, mgf_smul_measure,
    mgf_id_gaussianReal, mgf_id_gaussianReal,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - weight n),
    ENNReal.toReal_ofReal (weight_pos n).le, hn]
  simp only [zero_mul, zero_add]
  congr 1
  · congr 2
    ring
  · unfold weight
    rw [show Real.exp (-(n : ℝ)) / 2 = (1/2) * Real.exp (-(n : ℝ)) by ring,
      mul_assoc, ← Real.exp_add]
    congr 2
    ring

-- The larger of the two exponential terms controls the limiting cumulant.
private theorem cgf_tendsto (t : ℝ) :
    Tendsto (fun n => cgf id (mix n) t / (n : ℝ)) atTop (𝓝 (K t)) := by
  have hzero : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ => K t - Real.log 2 / (n : ℝ)) atTop (𝓝 (K t)) := by
    simpa using tendsto_const_nhds.sub hzero
  have hhi : Tendsto (fun n : ℕ => K t + Real.log 2 / (n : ℝ)) atTop (𝓝 (K t)) := by
    simpa using tendsto_const_nhds.add hzero
  have hbounds (n : ℕ) (hn : 0 < n) :
      K t - Real.log 2 / (n : ℝ) ≤ cgf id (mix n) t / (n : ℝ) ∧
      cgf id (mix n) t / (n : ℝ) ≤ K t + Real.log 2 / (n : ℝ) := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hw := weight_le n
    have hw' := (weight_pos n).le
    have h1 : Real.exp ((n : ℝ) * (t^2/2)) ≤ Real.exp ((n : ℝ) * K t) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hnR.le
      exact le_add_of_nonneg_right (le_max_left _ _)
    have h2 : Real.exp ((n : ℝ) * (t^2/2+(t-1))) ≤ Real.exp ((n : ℝ) * K t) := by
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (add_le_add_right (le_max_right _ _) _) hnR.le)
    have hl : (1/2) * Real.exp ((n : ℝ) * K t) ≤ mgf id (mix n) t := by
      rw [mgf_mix]
      by_cases ht : 0 ≤ t-1
      · rw [K, max_eq_right ht]
        exact le_add_of_nonneg_left (mul_nonneg (by linarith) (Real.exp_pos _).le)
      · rw [K, max_eq_left (le_of_not_ge ht), add_zero]
        calc
          _ ≤ (1 - weight n) * Real.exp ((n : ℝ) * (t^2/2)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
    have hu : mgf id (mix n) t ≤ 2 * Real.exp ((n : ℝ) * K t) := by
      rw [mgf_mix]
      have hleft : (1 - weight n) * Real.exp ((n : ℝ) * (t^2/2)) ≤ Real.exp ((n : ℝ) * K t) := by
        simpa using mul_le_mul (show 1 - weight n ≤ 1 by linarith) h1 (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 1)
      have hright : (1/2) * Real.exp ((n : ℝ) * (t^2/2+(t-1))) ≤ Real.exp ((n : ℝ) * K t) := by
        simpa using mul_le_mul (by norm_num : (1/2:ℝ) ≤ 1) h2 (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 1)
      linarith
    have hp : 0 < mgf id (mix n) t := lt_of_lt_of_le (by positivity) hl
    have hlogl := Real.log_le_log (by positivity) hl
    have hlogu := Real.log_le_log hp hu
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp,
      Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hlogl
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hlogu
    change _ ≤ Real.log (mgf id (mix n) t) / (n : ℝ) ∧
      Real.log (mgf id (mix n) t) / (n : ℝ) ≤ _
    constructor
    · apply (le_div_iff₀ hnR).2
      rw [sub_mul, div_mul_cancel₀ _ hnR.ne']
      nlinarith
    · apply (div_le_iff₀ hnR).2
      rw [add_mul, div_mul_cancel₀ _ hnR.ne']
      nlinarith
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hpos.mono fun n hn => (hbounds n hn).1) (hpos.mono fun n hn => (hbounds n hn).2)

private theorem gaussian_upper (m t a : ℝ) (n : ℕ) (ht : 0 ≤ t) :
    gaussianReal m (n : ℝ≥0) (Ici a) ≤
      ENNReal.ofReal (Real.exp (-t*a + (m*t+(n:ℝ)*t^2/2))) := by
  have h := measure_ge_le_exp_cgf (μ := gaussianReal m (n : ℝ≥0)) (X := id) a ht
    (integrable_exp_mul_gaussianReal t)
  rw [cgf_gaussianReal (μ := m) (v := (n : ℝ≥0)) (by simp)] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ (Ici a))]
  apply ENNReal.ofReal_le_ofReal
  simpa [Measure.real, Ici] using h

-- Bound each component using its own Chernoff slope.
private theorem mix_upper (n : ℕ) :
    mix n (Ici ((n : ℝ)*(23/16))) ≤ ENNReal.ofReal (2 * Real.exp (- (33/32) * (n : ℝ))) := by
  have h0 := gaussian_upper 0 (3/2) ((n : ℝ)*(23/16)) n (by norm_num)
  have h1 := gaussian_upper n (1/2) ((n : ℝ)*(23/16)) n (by norm_num)
  rw [show -(3/2:ℝ)*((n:ℝ)*(23/16))+(0*(3/2)+(n:ℝ)*(3/2)^2/2)= -(33/32)*(n:ℝ) by ring] at h0
  rw [show -(1/2:ℝ)*((n:ℝ)*(23/16))+((n:ℝ)*(1/2)+(n:ℝ)*(1/2)^2/2)= -(3/32)*(n:ℝ) by ring] at h1
  let E := Real.exp (-(33/32)*(n:ℝ))
  have hw1 : ENNReal.ofReal (1 - weight n) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (weight_pos n).le)
  have hweighted : ENNReal.ofReal (weight n) * ENNReal.ofReal (Real.exp (-(3/32)*(n:ℝ))) ≤
      ENNReal.ofReal E := by
    rw [← ENNReal.ofReal_mul (weight_pos n).le]
    apply ENNReal.ofReal_le_ofReal
    unfold weight E
    rw [show Real.exp (-(n:ℝ))/2 = (1/2)*Real.exp (-(n:ℝ)) by ring, mul_assoc, ← Real.exp_add,
      show -(n:ℝ)+ -(3/32)*(n:ℝ) = -(35/32)*(n:ℝ) by ring]
    calc
      _ ≤ Real.exp (-(35/32)*(n:ℝ)) := by
        simpa using mul_le_mul_of_nonneg_right (by norm_num : (1/2:ℝ) ≤ 1) (Real.exp_pos _).le
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simp only [mix, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ 1 * ENNReal.ofReal E + ENNReal.ofReal E := by
      exact add_le_add (mul_le_mul' hw1 h0) ((by gcongr : ENNReal.ofReal (weight n) * _ ≤ ENNReal.ofReal (weight n) * ENNReal.ofReal (Real.exp (-(3/32)*(n:ℝ)))).trans hweighted)
    _ = _ := by
      rw [one_mul, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      congr 1
      ring

private theorem scaled_bound (n : ℕ) (hn : 64 ≤ n) {R : ℝ≥0∞}
    (hR : R ≤ mix n (Ici ((n : ℝ)*(23/16)))) :
    scaledLog n R ≤ ((-(65/64) : ℝ) : EReal) := by
  have hnR : (64:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n:ℝ) := by linarith
  have h2 : (2:ℝ) ≤ Real.exp ((n:ℝ)/64) := by
    linarith [Real.add_one_le_exp ((n:ℝ)/64)]
  have h := hR.trans (mix_upper n)
  have hb : R ≤ ENNReal.ofReal (Real.exp (-(65/64)*(n:ℝ))) := by
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ Real.exp ((n:ℝ)/64) * Real.exp (-(33/32)*(n:ℝ)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hl := ENNReal.log_le_log hb
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hl
  unfold scaledLog
  have hm : (0:EReal) ≤ ((1/(n:ℝ):ℝ):EReal) := by exact_mod_cast (show 0 ≤ (1/(n:ℝ):ℝ) by positivity)
  calc
    _ ≤ ((1/(n:ℝ):ℝ):EReal) * ((-(65/64)*(n:ℝ):ℝ):EReal) := by gcongr
    _ = _ := by rw [← EReal.coe_mul]; congr 1; field_simp

private theorem legendre_at : legendre K (3/2) = ((1:ℝ):EReal) := by
  apply le_antisymm
  · apply iSup_le
    intro t
    change ((t*(3/2) - K t : ℝ) : EReal) ≤ ((1:ℝ):EReal)
    apply EReal.coe_le_coe_iff.mpr
    unfold K
    by_cases ht : t ≤ 1
    · rw [max_eq_left (by linarith)]
      nlinarith [sq_nonneg (t-1)]
    · rw [max_eq_right (by linarith)]
      nlinarith [sq_nonneg (t-1)]

  · refine le_iSup_of_le (1 : ℝ) ?_
    norm_num [K]

private theorem not_ldp : ¬ hasLDP mix K := by
  intro h
  let G : Set ℝ := Ioi (23/16)
  have hG : IsOpen G := isOpen_Ioi
  have hInf : (⨅ a : G, legendre K a) ≤ ((1:ℝ):EReal) := by
    exact (iInf_le _ ⟨3/2, by norm_num [G]⟩).trans legendre_at.le
  have hLow := h.2 G hG
  have hUpper : liminf (fun n => scaledLog n (mix n ((fun x : ℝ => x / (n : ℝ)) ⁻¹' G))) atTop
      ≤ ((-(65/64):ℝ):EReal) := by
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (64 : ℕ)] with n hn
    apply scaled_bound n hn
    apply measure_mono
    intro x hx
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    change 23/16 < x / (n:ℝ) at hx
    exact ((lt_div_iff₀ hn').mp hx).le.trans_eq' (mul_comm _ _)
  have hNeg : ((-1:ℝ):EReal) ≤ -(⨅ a : G, legendre K a) := by
    simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr hInf
  exact (not_le_of_gt (EReal.coe_lt_coe_iff.mpr (by norm_num : (-(65/64):ℝ) < -1)))
    (hNeg.trans (hLow.trans hUpper))

private theorem mean_limit :
    Tendsto (fun n => (∫ x, x ∂mix n) / (n:ℝ)) atTop (𝓝 0) := by
  have hneg : Tendsto (fun n : ℕ => -(n:ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hw : Tendsto weight atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)) / 2) atTop (𝓝 0)
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp hneg).div_const 2
  refine hw.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h0 := (memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := 0) (v := (n:ℝ≥0)) 1)).smul_measure
    (c := ENNReal.ofReal (1-weight n)) (by simp)
  have h1 := (memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := (n:ℝ)) (v := (n:ℝ≥0)) 1)).smul_measure
    (c := ENNReal.ofReal (weight n)) (by simp)
  change Integrable (fun x : ℝ => x) _ at h0 h1
  unfold mix
  rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
    integral_id_gaussianReal, integral_id_gaussianReal, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
    ENNReal.toReal_ofReal (weight_pos n).le, mul_div_cancel_right₀ _ hnR]

-- The same mixture also violates the claimed tail limit above its limiting mean.
private theorem not_tail :
    ¬ ∃ m : ℝ, Tendsto (fun n => (∫ x, x ∂mix n) / (n:ℝ)) atTop (𝓝 m) ∧
      ∀ a > m, Tendsto (fun n => scaledLog n (mix n (Ici ((n:ℝ)*a))))
        atTop (𝓝 (-legendre K a)) := by
  rintro ⟨m, hm, ht⟩
  have hm0 : m = 0 := tendsto_nhds_unique hm mean_limit
  have hlim := ht (3/2) (by linarith)
  rw [legendre_at, ← EReal.coe_neg] at hlim
  have hupper : ∀ᶠ n : ℕ in atTop, scaledLog n (mix n (Ici ((n:ℝ)*(3/2)))) ≤
      ((-(65/64):ℝ):EReal) := by
    filter_upwards [eventually_ge_atTop (64 : ℕ)] with n hn
    apply scaled_bound n hn
    apply measure_mono
    exact Ici_subset_Ici.mpr (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  exact (not_le_of_gt (EReal.coe_lt_coe_iff.mpr (by norm_num : (-(65/64):ℝ) < -1)))
    (le_of_tendsto hlim hupper)

end GaussianMixture

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429519.main) := by
  intro h
  have hclaim := h GaussianMixture.mix (fun n _ => GaussianMixture.isProbability_mix n)
    (fun n t _ => GaussianMixture.exp_integrable n t)
    GaussianMixture.K GaussianMixture.cgf_tendsto GaussianMixture.strict_K
  exact GaussianMixture.not_ldp hclaim.1
