import OMAStatements.S_mo_507693

-- Problem: Ramanujan pi series and harmonic numbers (mo-507693)
-- Upstream: statements/mo-507693.lean (declaration OMA.S_mo_507693.main)
-- Credit: @eoin-or

open MeasureTheory Set Filter Real
open scoped Topology

namespace Mo507693Proof


noncomputable def ellK (m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - m * Real.sin θ ^ 2)

lemma real_betaIntegral_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have h1 := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa) (by simpa)
  have h2 : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ (b - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu0 : 0 ≤ u := le_of_lt hu.1
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    push_cast
    rw [Complex.ofReal_cpow hu0, Complex.ofReal_cpow hu1]
    simp
  rw [h2, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add,
      Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      Complex.ofReal_inj] at h1
  rw [← h1, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

lemma real_betaIntegral_integrableOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u ^ (a - 1) * (1 - u) ^ (b - 1)) (Ioo 0 1) volume := by
  have hc := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ)) (by simpa) (by simpa)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hc
  have hre : IntegrableOn (fun u : ℝ => ((u : ℂ) ^ ((a : ℂ) - 1) * (1 - (u : ℂ)) ^ ((b : ℂ) - 1)).re)
      (Ioo 0 1) volume := hc.re
  refine IntegrableOn.congr_fun hre (fun u hu => ?_) measurableSet_Ioo
  have hu0 : 0 ≤ u := le_of_lt hu.1
  have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr (le_of_lt hu.2)
  have hval : (u : ℂ) ^ ((a : ℂ) - 1) * (1 - (u : ℂ)) ^ ((b : ℂ) - 1) =
      ((u ^ (a - 1) * (1 - u) ^ (b - 1) : ℝ) : ℂ) := by
    have hsub : (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub, Complex.ofReal_mul, Complex.ofReal_cpow hu0, Complex.ofReal_cpow hu1]
    push_cast; rfl
  change ((u : ℂ) ^ ((a : ℂ) - 1) * (1 - (u : ℂ)) ^ ((b : ℂ) - 1)).re = _
  rw [hval, Complex.ofReal_re]

lemma two_mul_ellK_eq_Ioo {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    2 * ellK m = ∫ θ in Ioo (0 : ℝ) Real.pi, 1 / Real.sqrt (1 - m * Real.sin θ ^ 2) := by
  have hcont : Continuous fun θ : ℝ => 1 / Real.sqrt (1 - m * Real.sin θ ^ 2) := by
    refine continuous_const.div (Continuous.sqrt (by fun_prop)) (fun θ => ?_)
    have hpos : 0 < 1 - m * Real.sin θ ^ 2 := by
      have h1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      nlinarith
    exact (Real.sqrt_pos.mpr hpos).ne'
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := Real.pi / 2) (c := Real.pi)
    (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
  rw [← hsplit, two_mul, ellK]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ => 1 / Real.sqrt (1 - m * Real.sin θ ^ 2)) Real.pi (a := 0) (b := Real.pi / 2)
  have hsimp : (fun θ => 1 / Real.sqrt (1 - m * Real.sin (Real.pi - θ) ^ 2)) =
      (fun θ => 1 / Real.sqrt (1 - m * Real.sin θ ^ 2)) := by
    ext θ; rw [Real.sin_pi_sub]
  rw [hsimp] at hsub
  have hpi : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  rw [sub_zero, hpi] at hsub
  exact hsub

lemma cubic_trig_sub (s : ℝ) (hs : s ^ 2 = 1) :
    ∫ t in Ioi (0 : ℝ), 1 / Real.sqrt (t * (t ^ 2 + 3 * s * t + 3)) =
      2 / (3 : ℝ) ^ (1 / 4 : ℝ) * ellK ((2 - s * Real.sqrt 3) / 4) := by
  let φ : ℝ → ℝ := fun θ => Real.sqrt 3 * Real.tan (θ / 2) ^ 2
  let φ' : ℝ → ℝ := fun θ => Real.sqrt 3 * Real.tan (θ / 2) / Real.cos (θ / 2) ^ 2
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_pos : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, 0 < Real.cos (θ / 2) := fun θ hθ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hpi], by linarith [hθ.2]⟩
  have hsin_pos : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, 0 < Real.sin (θ / 2) := fun θ hθ =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, hpi])
  have htan_pos : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, 0 < Real.tan (θ / 2) := fun θ hθ => by
    rw [Real.tan_eq_sin_div_cos]; exact div_pos (hsin_pos θ hθ) (hcos_pos θ hθ)
  have hφ_deriv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivWithinAt φ (φ' θ) (Ioo 0 Real.pi) θ := by
    intro θ hθ
    have hc : Real.cos (θ / 2) ≠ 0 := (hcos_pos θ hθ).ne'
    have h1 : HasDerivAt (fun x => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun x => Real.tan (x / 2)) (1 / Real.cos (θ / 2) ^ 2 * (1 / 2)) θ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_tan hc).comp θ h1
    have h3 : HasDerivAt (fun x => Real.tan (x / 2) ^ 2)
        (2 * Real.tan (θ / 2) ^ (2 - 1) * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2))) θ :=
      h2.pow 2
    have h4 := h3.const_mul (Real.sqrt 3)
    refine h4.hasDerivWithinAt.congr_deriv ?_
    simp only [φ']
    ring
  have hφ_inj : InjOn φ (Ioo 0 Real.pi) := by
    intro a ha b hb hab
    have h1 : Real.tan (a / 2) ^ 2 = Real.tan (b / 2) ^ 2 := mul_left_cancel₀ hsqrt3.ne' hab
    have h2 : Real.tan (a / 2) = Real.tan (b / 2) := by
      have ha' := (htan_pos a ha).le
      have hb' := (htan_pos b hb).le
      nlinarith
    have h3 : a / 2 = b / 2 := Real.strictMonoOn_tan.injOn
      ⟨by linarith [ha.1, hpi], by linarith [ha.2]⟩ ⟨by linarith [hb.1, hpi], by linarith [hb.2]⟩ h2
    linarith
  have hφ_img : φ '' Ioo 0 Real.pi = Ioi 0 := by
    ext t
    simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact mul_pos hsqrt3 (sq_pos_of_pos (htan_pos θ hθ))
    · intro ht
      refine ⟨2 * Real.arctan (Real.sqrt (t / Real.sqrt 3)), ⟨?_, ?_⟩, ?_⟩
      · have : 0 < Real.arctan (Real.sqrt (t / Real.sqrt 3)) :=
          Real.arctan_pos.mpr (Real.sqrt_pos.mpr (div_pos ht hsqrt3))
        linarith
      · have := Real.arctan_lt_pi_div_two (Real.sqrt (t / Real.sqrt 3))
        linarith
      · simp only [φ]
        rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.tan_arctan,
            Real.sq_sqrt (div_nonneg ht.le hsqrt3.le), mul_div_cancel₀ _ hsqrt3.ne']
  rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj]
  have hm0 : 0 ≤ (2 - s * Real.sqrt 3) / 4 := by
    have h3 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hs1 : s ≤ 1 := by nlinarith
    have hs2 : -1 ≤ s := by nlinarith
    nlinarith
  have hm1 : (2 - s * Real.sqrt 3) / 4 < 1 := by
    have h3 : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs1 : s ≤ 1 := by nlinarith
    have hs2 : -1 ≤ s := by nlinarith
    nlinarith
  rw [show 2 / (3 : ℝ) ^ (1 / 4 : ℝ) * ellK ((2 - s * Real.sqrt 3) / 4) =
      (2 * ellK ((2 - s * Real.sqrt 3) / 4)) / (3 : ℝ) ^ (1 / 4 : ℝ) by ring,
      two_mul_ellK_eq_Ioo hm0 hm1, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  have hc := hcos_pos θ hθ
  have ha := hsin_pos θ hθ
  have hu := htan_pos θ hθ
  have hφ'pos : 0 < φ' θ := div_pos (mul_pos hsqrt3 hu) (sq_pos_of_pos hc)
  rw [smul_eq_mul, abs_of_pos hφ'pos]
  have hsin_double : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at this
    exact this
  have hcs : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrad_pos : 0 < 1 - (2 - s * Real.sqrt 3) / 4 * Real.sin θ ^ 2 := by
    have : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    nlinarith
  have hrad_eq : φ θ * (φ θ ^ 2 + 3 * s * φ θ + 3) =
      (3 * Real.sqrt 3) * (Real.tan (θ / 2) / Real.cos (θ / 2) ^ 2) ^ 2 *
        (1 - (2 - s * Real.sqrt 3) / 4 * Real.sin θ ^ 2) := by
    simp only [φ]
    rw [Real.tan_eq_sin_div_cos, hsin_double]
    field_simp [hc.ne']
    have h1 : Real.sin (θ / 2) ^ 4 + Real.cos (θ / 2) ^ 4 =
        1 - 2 * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 := by
      nlinarith [hcs]
    ring_nf at h1 ⊢
    rw [h3sq]
    linarith [h1]
  have h3p : (3 : ℝ) ^ (1 / 4 : ℝ) > 0 := Real.rpow_pos_of_pos (by norm_num) _
  have h3root : Real.sqrt (3 * Real.sqrt 3) = Real.sqrt 3 * (3 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hrad_eq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (div_nonneg hu.le (sq_nonneg _)), h3root]
  simp only [φ']
  have hsqrt_pos : 0 < Real.sqrt (1 - (2 - s * Real.sqrt 3) / 4 * Real.sin θ ^ 2) :=
    Real.sqrt_pos.mpr hrad_pos
  field_simp [hc.ne', hu.ne', hsqrt3.ne', h3p.ne', hsqrt_pos.ne']

lemma I1_eq_beta :
    ∫ t in Ioi (0 : ℝ), 1 / Real.sqrt (t * (t ^ 2 + 3 * 1 * t + 3)) =
      (1 / 3 : ℝ) * (Real.Gamma (1 / 6) * Real.Gamma (1 / 2) / Real.Gamma (2 / 3)) := by
  let ψ : ℝ → ℝ := fun u => u ^ (-(1 / 3 : ℝ)) - 1
  let ψ' : ℝ → ℝ := fun u => -(1 / 3 : ℝ) * u ^ (-(4 / 3 : ℝ))
  have hψ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' u) (Ioo 0 1) u := by
    intro u hu
    have h1 : HasDerivAt (fun x : ℝ => x ^ (-(1 / 3 : ℝ))) (-(1 / 3 : ℝ) * u ^ (-(1 / 3 : ℝ) - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')
    have h2 := h1.sub_const 1
    refine h2.hasDerivWithinAt.congr_deriv ?_
    simp only [ψ']; norm_num
  have hψ_inj : InjOn ψ (Ioo 0 1) := by
    intro a ha b hb hab
    have h1 : a ^ (-(1 / 3 : ℝ)) = b ^ (-(1 / 3 : ℝ)) := by linarith
    have h2 : (a ^ (-(1 / 3 : ℝ))) ^ (-3 : ℝ) = (b ^ (-(1 / 3 : ℝ))) ^ (-3 : ℝ) := by rw [h1]
    rw [← Real.rpow_mul ha.1.le, ← Real.rpow_mul hb.1.le] at h2
    norm_num at h2
    exact h2
  have hψ_img : ψ '' Ioo 0 1 = Ioi 0 := by
    ext t
    simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [ψ]
      have : (1 : ℝ) < u ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg hu.1.le, one_lt_inv_iff₀]
        refine ⟨Real.rpow_pos_of_pos hu.1 _, ?_⟩
        calc u ^ (1 / 3 : ℝ) < 1 ^ (1 / 3 : ℝ) := Real.rpow_lt_rpow hu.1.le hu.2 (by norm_num)
          _ = 1 := Real.one_rpow _
      linarith
    · intro ht
      let u := (t + 1) ^ (-3 : ℝ)
      have hu0 : 0 < u := Real.rpow_pos_of_pos (by linarith) _
      have hu1 : u < 1 := by
        simp only [u]
        rw [Real.rpow_neg (by linarith), inv_lt_one_iff₀]
        right
        calc (1 : ℝ) = 1 ^ (3 : ℝ) := (Real.one_rpow _).symm
          _ < (t + 1) ^ (3 : ℝ) := Real.rpow_lt_rpow (by norm_num) (by linarith) (by norm_num)
      refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
      simp only [ψ, u]
      rw [← Real.rpow_mul (by linarith : 0 ≤ t + 1)]
      norm_num
  rw [← hψ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj]
  have hbeta := real_betaIntegral_eq (a := (1 / 6 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hsum : (1 / 6 : ℝ) + 1 / 2 = 2 / 3 := by norm_num
  rw [hsum] at hbeta
  rw [← hbeta, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hψ'neg : ψ' u < 0 := by
    simp only [ψ']
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos hu0 _)
  rw [smul_eq_mul, abs_of_neg hψ'neg]
  have hcub : ψ u * (ψ u ^ 2 + 3 * 1 * ψ u + 3) = (1 - u) / u := by
    have h1 : ψ u * (ψ u ^ 2 + 3 * 1 * ψ u + 3) = (ψ u + 1) ^ 3 - 1 := by ring
    rw [h1]
    simp only [ψ, sub_add_cancel]
    have h3 : (u ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) = u⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      norm_num
      exact Real.rpow_neg_one u
    rw [h3]
    field_simp [hu0.ne']
  rw [hcub, Real.sqrt_div hu1.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simp only [ψ']
  have hpow1 : u ^ (-(4 / 3 : ℝ)) * u ^ (1 / 2 : ℝ) = u ^ ((1 / 6 : ℝ) - 1) := by
    rw [← Real.rpow_add hu0]; congr 1; norm_num
  have hpow2 : ((1 - u) ^ (1 / 2 : ℝ))⁻¹ = (1 - u) ^ ((1 / 2 : ℝ) - 1) := by
    rw [← Real.rpow_neg hu1.le]; congr 1; norm_num
  rw [one_div_div, div_eq_mul_inv]
  calc -(-(1 / 3 : ℝ) * u ^ (-(4 / 3 : ℝ))) * (u ^ (1 / 2 : ℝ) * ((1 - u) ^ (1 / 2 : ℝ))⁻¹)
      = (1 / 3 : ℝ) * ((u ^ (-(4 / 3 : ℝ)) * u ^ (1 / 2 : ℝ)) * ((1 - u) ^ (1 / 2 : ℝ))⁻¹) := by ring
    _ = (1 / 3 : ℝ) * (u ^ ((1 / 6 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1)) := by
        rw [hpow1, hpow2]

lemma J_eq_beta :
    ∫ t in Ioo (0 : ℝ) 1, 1 / Real.sqrt (t * (t ^ 2 + 3 * (-1) * t + 3)) =
      (1 / 3 : ℝ) * (Real.Gamma (1 / 3) * Real.Gamma (1 / 2) / Real.Gamma (5 / 6)) ∧
    IntegrableOn (fun t : ℝ => 1 / Real.sqrt (t * (t ^ 2 + 3 * (-1) * t + 3))) (Ioo 0 1) volume := by
  let ψ : ℝ → ℝ := fun u => 1 - u ^ (1 / 3 : ℝ)
  let ψ' : ℝ → ℝ := fun u => -(1 / 3 : ℝ) * u ^ (-(2 / 3 : ℝ))
  have hψ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' u) (Ioo 0 1) u := by
    intro u hu
    have h1 : HasDerivAt (fun x : ℝ => x ^ (1 / 3 : ℝ)) ((1 / 3 : ℝ) * u ^ ((1 / 3 : ℝ) - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')
    have h2 := (hasDerivAt_const u (1 : ℝ)).sub h1
    refine h2.hasDerivWithinAt.congr_deriv ?_
    simp only [ψ']; norm_num
  have hψ_inj : InjOn ψ (Ioo 0 1) := by
    intro a ha b hb hab
    have h1 : a ^ (1 / 3 : ℝ) = b ^ (1 / 3 : ℝ) := by linarith
    have h2 : (a ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = (b ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by rw [h1]
    rw [← Real.rpow_mul ha.1.le, ← Real.rpow_mul hb.1.le] at h2
    norm_num at h2
    exact h2
  have hψ_img : ψ '' Ioo 0 1 = Ioo 0 1 := by
    ext t
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [ψ]
      have hpos : 0 < u ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hu.1 _
      have hlt : u ^ (1 / 3 : ℝ) < 1 := by
        calc u ^ (1 / 3 : ℝ) < 1 ^ (1 / 3 : ℝ) := Real.rpow_lt_rpow hu.1.le hu.2 (by norm_num)
          _ = 1 := Real.one_rpow _
      exact ⟨by linarith, by linarith⟩
    · intro ht
      let u := (1 - t) ^ (3 : ℝ)
      have hu0 : 0 < u := Real.rpow_pos_of_pos (by linarith [ht.2]) _
      have hu1 : u < 1 := by
        calc (1 - t) ^ (3 : ℝ) < 1 ^ (3 : ℝ) := Real.rpow_lt_rpow (by linarith [ht.2]) (by linarith [ht.1]) (by norm_num)
          _ = 1 := Real.one_rpow _
      refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
      simp only [ψ, u]
      rw [← Real.rpow_mul (by linarith [ht.2] : 0 ≤ 1 - t)]
      norm_num
  have hfun : ∀ u ∈ Ioo (0 : ℝ) 1,
      |ψ' u| • (1 / Real.sqrt (ψ u * (ψ u ^ 2 + 3 * (-1) * ψ u + 3))) =
        (1 / 3 : ℝ) * (u ^ ((1 / 3 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1)) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hψ'neg : ψ' u < 0 := mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos hu0 _)
    rw [smul_eq_mul, abs_of_neg hψ'neg]
    have hcub : ψ u * (ψ u ^ 2 + 3 * (-1) * ψ u + 3) = 1 - u := by
      have h1 : ψ u * (ψ u ^ 2 + 3 * (-1) * ψ u + 3) = 1 - (1 - ψ u) ^ 3 := by ring
      rw [h1]
      simp only [ψ, sub_sub_cancel]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      norm_num
    rw [hcub, Real.sqrt_eq_rpow]
    simp only [ψ']
    have hpow1 : u ^ (-(2 / 3 : ℝ)) = u ^ ((1 / 3 : ℝ) - 1) := by congr 1; norm_num
    have hpow2 : 1 / (1 - u) ^ (1 / 2 : ℝ) = (1 - u) ^ ((1 / 2 : ℝ) - 1) := by
      rw [one_div, ← Real.rpow_neg hu1.le]; congr 1; norm_num
    rw [hpow1, hpow2]; ring
  constructor
  · rw [← hψ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj]
    have hbeta := real_betaIntegral_eq (a := (1 / 3 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hsum : (1 / 3 : ℝ) + 1 / 2 = 5 / 6 := by norm_num
    rw [hsum] at hbeta
    rw [← hbeta, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo hfun
  · rw [← hψ_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj]
    have hint : IntegrableOn (fun u : ℝ => (1 / 3 : ℝ) * (u ^ ((1 / 3 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1))) (Ioo 0 1) volume :=
      (real_betaIntegral_integrableOn (a := (1 / 3 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (1 / 3 : ℝ)
    exact IntegrableOn.congr_fun hint (fun u hu => (hfun u hu).symm) measurableSet_Ioo

lemma I0_eq_beta :
    ∫ t in Ioi (1 : ℝ), 1 / Real.sqrt (t * (t ^ 2 + 3 * (-1) * t + 3)) =
      (1 / 3 : ℝ) * (Real.Gamma (1 / 6) * Real.Gamma (1 / 3) / Real.Gamma (1 / 2)) ∧
    IntegrableOn (fun t : ℝ => 1 / Real.sqrt (t * (t ^ 2 + 3 * (-1) * t + 3))) (Ioi 1) volume := by
  let ψ : ℝ → ℝ := fun u => 1 + (u⁻¹ - 1) ^ (1 / 3 : ℝ)
  let ψ' : ℝ → ℝ := fun u => -(1 / 3 : ℝ) * (u⁻¹ - 1) ^ (-(2 / 3 : ℝ)) * u⁻¹ ^ 2
  have hψ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' u) (Ioo 0 1) u := by
    intro u hu
    have hu1 : 0 < u⁻¹ - 1 := by
      have : 1 < u⁻¹ := one_lt_inv_iff₀.mpr ⟨hu.1, hu.2⟩
      linarith
    have h1 : HasDerivAt (fun x : ℝ => x⁻¹ - 1) (-(u ^ 2)⁻¹) u := (hasDerivAt_inv hu.1.ne').sub_const 1
    have h2 : HasDerivAt (fun x : ℝ => (x⁻¹ - 1) ^ (1 / 3 : ℝ))
        ((1 / 3 : ℝ) * (u⁻¹ - 1) ^ ((1 / 3 : ℝ) - 1) * (-(u ^ 2)⁻¹)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (Or.inl hu1.ne')).comp u h1
    have h3 := h2.const_add 1
    refine h3.hasDerivWithinAt.congr_deriv ?_
    simp only [ψ', inv_pow]
    have : (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) := by norm_num
    rw [this]; ring
  have hψ_inj : InjOn ψ (Ioo 0 1) := by
    intro a ha b hb hab
    have ha1 : 0 ≤ a⁻¹ - 1 := by have : 1 < a⁻¹ := one_lt_inv_iff₀.mpr ⟨ha.1, ha.2⟩; linarith
    have hb1 : 0 ≤ b⁻¹ - 1 := by have : 1 < b⁻¹ := one_lt_inv_iff₀.mpr ⟨hb.1, hb.2⟩; linarith
    have h1 : (a⁻¹ - 1) ^ (1 / 3 : ℝ) = (b⁻¹ - 1) ^ (1 / 3 : ℝ) := by linarith
    have h2 : ((a⁻¹ - 1) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = ((b⁻¹ - 1) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by rw [h1]
    rw [← Real.rpow_mul ha1, ← Real.rpow_mul hb1] at h2
    norm_num at h2
    exact h2
  have hψ_img : ψ '' Ioo 0 1 = Ioi 1 := by
    ext t
    simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [ψ]
      have hu1 : 0 < u⁻¹ - 1 := by have : 1 < u⁻¹ := one_lt_inv_iff₀.mpr ⟨hu.1, hu.2⟩; linarith
      have := Real.rpow_pos_of_pos hu1 (1 / 3 : ℝ)
      linarith
    · intro ht
      let u := (1 + (t - 1) ^ 3)⁻¹
      have hpos : 0 < 1 + (t - 1) ^ 3 := by positivity
      have hgt : 1 < 1 + (t - 1) ^ 3 := by
        have : 0 < (t - 1) ^ 3 := pow_pos (by linarith) 3
        linarith
      refine ⟨u, ⟨inv_pos.mpr hpos, inv_lt_one_iff₀.mpr (Or.inr hgt)⟩, ?_⟩
      simp only [ψ, u, inv_inv, add_sub_cancel_left]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ t - 1)]
      norm_num
  have hfun : ∀ u ∈ Ioo (0 : ℝ) 1,
      |ψ' u| • (1 / Real.sqrt (ψ u * (ψ u ^ 2 + 3 * (-1) * ψ u + 3))) =
        (1 / 3 : ℝ) * (u ^ ((1 / 6 : ℝ) - 1) * (1 - u) ^ ((1 / 3 : ℝ) - 1)) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have huinv : 0 < u⁻¹ - 1 := by have : 1 < u⁻¹ := one_lt_inv_iff₀.mpr ⟨hu.1, hu.2⟩; linarith
    have hψ'neg : ψ' u < 0 := by
      simp only [ψ']
      have h1 : 0 < (u⁻¹ - 1) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos huinv _
      have h2 : 0 < u⁻¹ ^ 2 := by positivity
      nlinarith
    rw [smul_eq_mul, abs_of_neg hψ'neg]
    have hcub : ψ u * (ψ u ^ 2 + 3 * (-1) * ψ u + 3) = u⁻¹ := by
      have h1 : ψ u * (ψ u ^ 2 + 3 * (-1) * ψ u + 3) = 1 + (ψ u - 1) ^ 3 := by ring
      rw [h1]
      simp only [ψ, add_sub_cancel_left]
      rw [← Real.rpow_natCast, ← Real.rpow_mul huinv.le]
      norm_num
    rw [hcub, Real.sqrt_inv, Real.sqrt_eq_rpow]
    simp only [ψ']
    have hfrac : u⁻¹ - 1 = (1 - u) / u := by field_simp [hu0.ne']
    rw [hfrac, Real.div_rpow hu1.le hu0.le]
    have h1 : (1 - u) ^ (-(2 / 3 : ℝ)) = (1 - u) ^ ((1 / 3 : ℝ) - 1) := by congr 1; norm_num
    have h2 : (u ^ (-(2 / 3 : ℝ)))⁻¹ * u⁻¹ ^ 2 * u ^ (1 / 2 : ℝ) = u ^ ((1 / 6 : ℝ) - 1) := by
      rw [← Real.rpow_neg hu0.le, neg_neg, ← Real.rpow_neg_one, ← Real.rpow_natCast,
          ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
      congr 1; norm_num
    rw [h1, div_eq_mul_inv, one_div, inv_inv]
    calc -(-(1 / 3 : ℝ) * ((1 - u) ^ ((1 / 3 : ℝ) - 1) * (u ^ (-(2 / 3 : ℝ)))⁻¹) * u⁻¹ ^ 2) *
          u ^ (1 / 2 : ℝ)
        = (1 / 3 : ℝ) * (((u ^ (-(2 / 3 : ℝ)))⁻¹ * u⁻¹ ^ 2 * u ^ (1 / 2 : ℝ)) *
            (1 - u) ^ ((1 / 3 : ℝ) - 1)) := by ring
      _ = (1 / 3 : ℝ) * (u ^ ((1 / 6 : ℝ) - 1) * (1 - u) ^ ((1 / 3 : ℝ) - 1)) := by rw [h2]
  constructor
  · rw [← hψ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj]
    have hbeta := real_betaIntegral_eq (a := (1 / 6 : ℝ)) (b := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
    have hsum : (1 / 6 : ℝ) + 1 / 3 = 1 / 2 := by norm_num
    rw [hsum] at hbeta
    rw [← hbeta, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo hfun
  · rw [← hψ_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj]
    have hint : IntegrableOn (fun u : ℝ => (1 / 3 : ℝ) * (u ^ ((1 / 6 : ℝ) - 1) * (1 - u) ^ ((1 / 3 : ℝ) - 1))) (Ioo 0 1) volume :=
      (real_betaIntegral_integrableOn (a := (1 / 6 : ℝ)) (b := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).const_mul (1 / 3 : ℝ)
    exact IntegrableOn.congr_fun hint (fun u hu => (hfun u hu).symm) measurableSet_Ioo

lemma gamma_identities :
    Real.Gamma (1 / 6) * Real.Gamma (5 / 6) = 2 * Real.pi ∧
    Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 ∧
    Real.Gamma (1 / 3) * Real.Gamma (5 / 6) =
      Real.Gamma (2 / 3) * (2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt Real.pi := by
  refine ⟨?_, ?_, ?_⟩
  · have h := Real.Gamma_mul_Gamma_one_sub (1 / 6 : ℝ)
    have h1 : (1 : ℝ) - 1 / 6 = 5 / 6 := by norm_num
    have h2 : Real.pi * (1 / 6 : ℝ) = Real.pi / 6 := by ring
    rw [h1, h2, Real.sin_pi_div_six] at h
    linarith
  · have h := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    have h1 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    have h2 : Real.pi * (1 / 3 : ℝ) = Real.pi / 3 := by ring
    rw [h1, h2, Real.sin_pi_div_three] at h
    rw [h]; field_simp
  · have h := Real.Gamma_mul_Gamma_add_half (1 / 3 : ℝ)
    have h1 : (1 / 3 : ℝ) + 1 / 2 = 5 / 6 := by norm_num
    have h2 : 2 * (1 / 3 : ℝ) = 2 / 3 := by norm_num
    have h3 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
    rw [h1, h2, h3] at h
    exact h

lemma singular_ellK_ratio :
    ellK ((2 + Real.sqrt 3) / 4) = Real.sqrt 3 * ellK ((2 - Real.sqrt 3) / 4) := by
  have h1 := cubic_trig_sub 1 (by norm_num)
  have h2 := cubic_trig_sub (-1) (by norm_num)
  simp only [one_mul, neg_one_mul, sub_neg_eq_add] at h1 h2
  rw [I1_eq_beta] at h1
  have hsplit : ∫ t in Ioi (0 : ℝ), 1 / Real.sqrt (t * (t ^ 2 + 3 * (-1) * t + 3)) =
      (∫ t in Ioo (0 : ℝ) 1, 1 / Real.sqrt (t * (t ^ 2 + 3 * (-1) * t + 3))) +
      (∫ t in Ioi (1 : ℝ), 1 / Real.sqrt (t * (t ^ 2 + 3 * (-1) * t + 3))) := by
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hJ_Ioc : IntegrableOn (fun t : ℝ => 1 / Real.sqrt (t * (t ^ 2 + 3 * (-1) * t + 3))) (Ioc 0 1) volume :=
      J_eq_beta.2.congr_set_ae Ioo_ae_eq_Ioc.symm
    rw [hunion, setIntegral_union (disjoint_left.mpr fun x (h1 : x ∈ Ioc (0 : ℝ) 1) (h2 : x ∈ Ioi (1 : ℝ)) =>
        by linarith [h1.2, mem_Ioi.mp h2])
      measurableSet_Ioi hJ_Ioc I0_eq_beta.2,
      integral_Ioc_eq_integral_Ioo]
  rw [hsplit, J_eq_beta.1, I0_eq_beta.1] at h2
  obtain ⟨hg1, hg2, _⟩ := gamma_identities
  have hg16 : 0 < Real.Gamma (1 / 6) := Real.Gamma_pos_of_pos (by norm_num)
  have hg13 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hg12 : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hg23 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hg56 : 0 < Real.Gamma (5 / 6) := Real.Gamma_pos_of_pos (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have h3p : 0 < (3 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrel : (1 / 3 : ℝ) * (Real.Gamma (1 / 3) * Real.Gamma (1 / 2) / Real.Gamma (5 / 6)) +
      (1 / 3 : ℝ) * (Real.Gamma (1 / 6) * Real.Gamma (1 / 3) / Real.Gamma (1 / 2)) =
      Real.sqrt 3 * ((1 / 3 : ℝ) * (Real.Gamma (1 / 6) * Real.Gamma (1 / 2) / Real.Gamma (2 / 3))) := by
    rw [hg12]
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hG16 : Real.Gamma (1 / 6) = 2 * Real.pi / Real.Gamma (5 / 6) := by
      field_simp [hg56.ne']; linarith [hg1]
    have hG23 : Real.Gamma (2 / 3) = 2 * Real.pi / (Real.sqrt 3 * Real.Gamma (1 / 3)) := by
      field_simp [hsqrt3.ne', hg13.ne'] at hg2 ⊢; linarith
    rw [hG16, hG23]
    field_simp [hg56.ne', hg13.ne', hpi.ne', hsqrt3.ne', (Real.sqrt_pos.mpr hpi).ne']
    nlinarith [hsqpi, hsq3]
  rw [hrel, h1] at h2
  have hcoeff : 2 / (3 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := div_ne_zero (by norm_num) h3p.ne'
  have : 2 / (3 : ℝ) ^ (1 / 4 : ℝ) * ellK ((2 + Real.sqrt 3) / 4) =
      2 / (3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt 3 * ellK ((2 - Real.sqrt 3) / 4)) := by
    linarith [h2]
  exact mul_left_cancel₀ hcoeff this

lemma singular_ellK_sq :
    (2 / Real.pi * ellK ((2 - Real.sqrt 3) / 4)) ^ 2 =
      (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 6) / (4 * Real.rpow 2 (2 / 3) * Real.pi ^ 4) := by
  have h1 := cubic_trig_sub 1 (by norm_num)
  simp only [one_mul] at h1
  rw [I1_eq_beta] at h1
  obtain ⟨hg1, hg2, hg3⟩ := gamma_identities
  have hg16 : 0 < Real.Gamma (1 / 6) := Real.Gamma_pos_of_pos (by norm_num)
  have hg13 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hg12 : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hg23 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hg56 : 0 < Real.Gamma (5 / 6) := Real.Gamma_pos_of_pos (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3p : 0 < (3 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2p1 : 0 < (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2p2 : 0 < Real.rpow 2 (2 / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have h2sq : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = Real.rpow 2 (2 / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h3sq4 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hK : ellK ((2 - Real.sqrt 3) / 4) =
      (3 : ℝ) ^ (1 / 4 : ℝ) * (Real.Gamma (1 / 6) * Real.sqrt Real.pi) / (6 * Real.Gamma (2 / 3)) := by
    rw [hg12] at h1
    field_simp [h3p.ne', hg23.ne'] at h1 ⊢
    linarith
  have hG23 : Real.Gamma (2 / 3) = 2 * Real.pi / (Real.sqrt 3 * Real.Gamma (1 / 3)) := by
    field_simp [hsqrt3.ne', hg13.ne'] at hg2 ⊢; linarith
  have hG16 : Real.Gamma (1 / 6) =
      Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2 / ((2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt Real.pi) := by
    have hmul : Real.Gamma (1 / 6) * (Real.Gamma (1 / 3) * Real.Gamma (5 / 6)) =
        2 * Real.pi * Real.Gamma (1 / 3) := by
      calc Real.Gamma (1 / 6) * (Real.Gamma (1 / 3) * Real.Gamma (5 / 6))
          = (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) * Real.Gamma (1 / 3) := by ring
        _ = 2 * Real.pi * Real.Gamma (1 / 3) := by rw [hg1]
    rw [hg3, hG23] at hmul
    field_simp [hsqrt3.ne', hg13.ne', h2p1.ne', hpi.ne', (Real.sqrt_pos.mpr hpi).ne'] at hmul ⊢
    linarith
  rw [hK, hG16, hG23]
  have hval : 2 / Real.pi *
      ((3 : ℝ) ^ (1 / 4 : ℝ) *
        (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2 /
          ((2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt Real.pi) * Real.sqrt Real.pi) /
        (6 * (2 * Real.pi / (Real.sqrt 3 * Real.Gamma (1 / 3))))) =
      (3 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 3) ^ 3 /
        (2 * (2 : ℝ) ^ (1 / 3 : ℝ) * Real.pi ^ 2) := by
    field_simp [hpi.ne', hsqrt3.ne', h2p1.ne', hg13.ne', (Real.sqrt_pos.mpr hpi).ne']
    nlinarith [hsq3]
  rw [hval, div_pow, mul_pow, mul_pow, mul_pow, h3sq4, h2sq]
  ring

noncomputable def c (n : ℕ) : ℝ := (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n

lemma c_zero : c 0 = 1 := by simp [c]

lemma c_pos (n : ℕ) : 0 < c n := by
  unfold c
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)

lemma c_le_one (n : ℕ) : c n ≤ 1 := by
  unfold c
  rw [div_le_one (by positivity)]
  have h : Nat.choose (2 * n) n ≤ 2 ^ (2 * n) := by
    calc Nat.choose (2 * n) n ≤ ∑ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (2 * n) := Nat.sum_range_choose (2 * n)
  exact_mod_cast h.trans_eq (by rw [pow_mul]; norm_num)

lemma nat_choose_two_mul_succ (n : ℕ) :
    (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have hsub1 : 2 * (n + 1) - (n + 1) = n + 1 := by omega
  have hsub2 : 2 * n - n = n := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hfac2 : (2 * (n + 1)).factorial = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfac1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  have heq : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) * ((n + 1) * n.factorial * n.factorial) =
      2 * (2 * n + 1) * Nat.choose (2 * n) n * ((n + 1) * n.factorial * n.factorial) := by
    calc (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) * ((n + 1) * n.factorial * n.factorial)
        = Nat.choose (2 * (n + 1)) (n + 1) * ((n + 1) * n.factorial) * ((n + 1) * n.factorial) := by ring
      _ = Nat.choose (2 * (n + 1)) (n + 1) * (n + 1).factorial * (n + 1).factorial := by rw [← hfac1]
      _ = (2 * (n + 1)).factorial := h1
      _ = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := hfac2
      _ = (2 * n + 2) * (2 * n + 1) * (Nat.choose (2 * n) n * n.factorial * n.factorial) := by rw [← h2]
      _ = 2 * (2 * n + 1) * Nat.choose (2 * n) n * ((n + 1) * n.factorial * n.factorial) := by ring
  have hpos : 0 < (n + 1) * n.factorial * n.factorial := by positivity
  exact Nat.eq_of_mul_eq_mul_right hpos heq

lemma c_succ (n : ℕ) : ((n : ℝ) + 1) * c (n + 1) = ((n : ℝ) + 1 / 2) * c n := by
  unfold c
  have h := congr_arg (Nat.cast (R := ℝ)) (nat_choose_two_mul_succ n)
  push_cast at h
  rw [pow_succ]
  field_simp
  linarith

noncomputable def hdiff (n : ℕ) : ℝ := (harmonic (2 * n) : ℝ) - (harmonic n : ℝ)

lemma hdiff_zero : hdiff 0 = 0 := by simp [hdiff]

lemma hdiff_succ (n : ℕ) :
    hdiff (n + 1) - hdiff n = 1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 2) := by
  unfold hdiff
  have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  rw [h2n, harmonic_succ, harmonic_succ, harmonic_succ]
  push_cast
  have h1 : (2 * (n : ℝ) + 1 + 1) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

lemma hdiff_nonneg (n : ℕ) : 0 ≤ hdiff n := by
  induction n with
  | zero => simp [hdiff_zero]
  | succ n ih =>
    have hs := hdiff_succ n
    have hpos : 0 ≤ 1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 2) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith

lemma hdiff_le (n : ℕ) : hdiff n ≤ (n : ℝ) := by
  induction n with
  | zero => simp [hdiff_zero]
  | succ n ih =>
    have hs := hdiff_succ n
    have hle1 : 1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 2) ≤ 1 := by
      have h1 : 1 / (2 * (n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h2 : 0 ≤ 1 / (2 * (n : ℝ) + 2) := by positivity
      linarith
    push_cast
    linarith

lemma summable_pow_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ d * r ^ n) := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  · refine summable_of_ratio_test_tendsto_lt_one hr1 ?_ ?_
    · exact Eventually.of_forall fun n => ne_of_gt (by positivity)
    · have hlim : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ d * r) atTop (𝓝 ((1 + 0) ^ d * r)) := by
        refine (Tendsto.pow ?_ d).mul_const r
        exact tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simp only [add_zero, one_pow, one_mul] at hlim
      refine hlim.congr' (Eventually.of_forall fun n => ?_)
      dsimp only
      have hp1 : 0 < ((n : ℝ) + 1) ^ d * r ^ n := by positivity
      have hp2 : 0 < ((n + 1 : ℕ) + 1 : ℝ) ^ d * r ^ (n + 1) := by positivity
      rw [Real.norm_of_nonneg hp1.le, Real.norm_of_nonneg hp2.le, pow_succ]
      push_cast
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hdiv : (((n : ℝ) + 1 + 1) / ((n : ℝ) + 1)) = 1 + 1 / ((n : ℝ) + 1) := by
        field_simp [h1]
      rw [← hdiv, div_pow]
      field_simp [hrpos.ne', h1]

lemma summable_poly_bound {a : ℕ → ℝ} {C : ℝ} {d : ℕ}
    (ha : ∀ n, |a n| ≤ C * ((n : ℝ) + 1) ^ d) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => a n * x ^ n) := by
  have hC : 0 ≤ C := by
    have h0 := ha 0
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  refine Summable.of_norm_bounded (g := fun n : ℕ => C * (((n : ℝ) + 1) ^ d * |x| ^ n))
    ((summable_pow_mul_geom (abs_nonneg x) hx d).mul_left C) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (abs_nonneg x) n)

lemma hasDerivAt_powerSeries {a : ℕ → ℝ} {C : ℝ} {d : ℕ}
    (ha : ∀ n, |a n| ≤ C * ((n : ℝ) + 1) ^ d) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun t => ∑' n : ℕ, a n * t ^ n) (∑' n : ℕ, a (n + 1) * ((n : ℝ) + 1) * x ^ n) x := by
  have hC : 0 ≤ C := by
    have h0 := ha 0
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  let r : ℝ := (|x| + 1) / 2
  have hr0 : 0 < r := by dsimp only [r]; have := abs_nonneg x; linarith
  have hxr : |x| < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  let g : ℕ → ℝ → ℝ := fun n t => a n * t ^ n
  let g' : ℕ → ℝ → ℝ := fun n t => match n with
    | 0 => 0
    | k + 1 => a (k + 1) * ((k : ℝ) + 1) * t ^ k
  let u : ℕ → ℝ := fun n => match n with
    | 0 => 0
    | k + 1 => C * ((k : ℝ) + 2) ^ (d + 1) * r ^ k
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hsum := (summable_pow_mul_geom hr0.le hr1 (d + 1)).mul_left (C * (2 : ℝ) ^ (d + 1))
    refine Summable.of_nonneg_of_le (fun k => by simp only [u]; positivity) (fun k => ?_) hsum
    simp only [u]
    have hk : (k : ℝ) + 2 ≤ 2 * ((k : ℝ) + 1) := by linarith
    have hpow : ((k : ℝ) + 2) ^ (d + 1) ≤ (2 * ((k : ℝ) + 1)) ^ (d + 1) :=
      pow_le_pow_left₀ (by positivity) hk (d + 1)
    rw [mul_pow] at hpow
    have : C * ((k : ℝ) + 2) ^ (d + 1) * r ^ k ≤ C * ((2 : ℝ) ^ (d + 1) * ((k : ℝ) + 1) ^ (d + 1)) * r ^ k := by
      gcongr
    linarith
  have hg : ∀ n y, y ∈ Ioo (-r) r → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    cases n with
    | zero =>
      simp only [g, g', pow_zero, mul_one]
      exact hasDerivAt_const y (a 0)
    | succ k =>
      simp only [g, g']
      have hd : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * y ^ k) y := by
        simpa using hasDerivAt_pow (k + 1) y
      have hd' := hd.const_mul (a (k + 1))
      refine hd'.congr_deriv ?_
      push_cast; ring
  have hg' : ∀ n y, y ∈ Ioo (-r) r → ‖g' n y‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [g', u]
    | succ k =>
      simp only [g', u, Real.norm_eq_abs, abs_mul, abs_pow]
      have hyr : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      have h1 : |a (k + 1)| ≤ C * ((k : ℝ) + 2) ^ d := by
        have h := ha (k + 1)
        rwa [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring] at h
      have h2 : |(k : ℝ) + 1| ≤ (k : ℝ) + 2 := by
        rw [abs_of_nonneg (by positivity)]; linarith
      have h3 : |y| ^ k ≤ r ^ k := pow_le_pow_left₀ (abs_nonneg y) hyr k
      calc |a (k + 1)| * |(k : ℝ) + 1| * |y| ^ k
          ≤ (C * ((k : ℝ) + 2) ^ d) * ((k : ℝ) + 2) * r ^ k := by gcongr
        _ = C * ((k : ℝ) + 2) ^ (d + 1) * r ^ k := by rw [pow_succ]; ring
  have hg0 : Summable fun n => g n 0 := by
    refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
    have hn0 : n ≠ 0 := by simpa using hn
    simp [g, zero_pow hn0]
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
    ⟨by linarith, hr0⟩ hg0 ⟨by linarith [(abs_lt.mp hxr).1], (abs_lt.mp hxr).2⟩
  refine hd.congr_deriv ?_
  have hts : Summable fun n => g' n x :=
    Summable.of_norm_bounded hu (fun n => hg' n x ⟨by linarith [(abs_lt.mp hxr).1], (abs_lt.mp hxr).2⟩)
  rw [hts.tsum_eq_zero_add]
  simp [g']

lemma tsum_shift_mul {a : ℕ → ℝ} {x : ℝ} (hs : Summable (fun n : ℕ => a n * x ^ n)) :
    x * (∑' n : ℕ, a (n + 1) * x ^ n) = (∑' n : ℕ, a n * x ^ n) - a 0 := by
  rw [← tsum_mul_left]
  have h1 : (fun n : ℕ => x * (a (n + 1) * x ^ n)) = (fun n : ℕ => a (n + 1) * x ^ (n + 1)) := by
    ext n; rw [pow_succ]; ring
  rw [h1, hs.tsum_eq_zero_add, pow_zero, mul_one]
  ring

/-! ### The binomial series `(1 - u)^(-1/2) = ∑ c n * u^n` and `ellK m = (π/2) * Y m` -/

noncomputable def G0 (u : ℝ) : ℝ := ∑' n : ℕ, c n * u ^ n
noncomputable def G0' (u : ℝ) : ℝ := ∑' n : ℕ, c (n + 1) * ((n : ℝ) + 1) * u ^ n

lemma hasDerivAt_G0 {u : ℝ} (hu : |u| < 1) : HasDerivAt G0 (G0' u) u :=
  hasDerivAt_powerSeries (C := 1) (d := 0)
    (fun n => by rw [abs_of_pos (c_pos n)]; simpa using c_le_one n) hu

lemma inv_sqrt_one_sub_eq_tsum {u : ℝ} (hu : |u| < 1) :
    1 / Real.sqrt (1 - u) = ∑' n : ℕ, c n * u ^ n := by
  have hode : ∀ t ∈ Ioo (-1 : ℝ) 1, (1 - t) * G0' t = (1 / 2 : ℝ) * G0 t := by
    intro t ht
    have hts : |t| < 1 := abs_lt.mpr ht
    have hsG : Summable (fun n : ℕ => c n * t ^ n) :=
      summable_poly_bound (C := 1) (d := 0) (fun n => by rw [abs_of_pos (c_pos n)]; simpa using c_le_one n) hts
    have hsG' : Summable (fun n : ℕ => c (n + 1) * ((n : ℝ) + 1) * t ^ n) :=
      summable_poly_bound (C := 1) (d := 1) (fun n => by
        rw [abs_of_pos (by positivity [c_pos (n + 1)])]
        have := c_le_one (n + 1); nlinarith) hts
    have hsN : Summable (fun n : ℕ => (c n * (n : ℝ)) * t ^ n) :=
      summable_poly_bound (C := 1) (d := 1) (fun n => by
        rw [abs_of_nonneg (by positivity [c_pos n])]
        have := c_le_one n; nlinarith) hts
    have hshift : t * G0' t = ∑' n : ℕ, (c n * (n : ℝ)) * t ^ n := by
      have h := tsum_shift_mul hsN
      simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
      exact h
    have hsub : (1 - t) * G0' t - (1 / 2 : ℝ) * G0 t = 0 := by
      have h1 : (1 - t) * G0' t = G0' t - t * G0' t := by ring
      rw [h1, hshift, G0', G0, ← tsum_mul_left]
      rw [← hsG'.tsum_sub hsN, ← (hsG'.sub hsN).tsum_sub (hsG.mul_left (1 / 2 : ℝ))]
      convert tsum_zero with n
      linear_combination (t ^ n) * c_succ n
    linarith
  have hconst : ∀ t ∈ Ioo (-1 : ℝ) 1, Real.sqrt (1 - t) * G0 t = 1 := by
    have hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun x => Real.sqrt (1 - x) * G0 x) 0 t := by
      intro t ht
      have hpos : 0 < 1 - t := by linarith [ht.2]
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun x => Real.sqrt (1 - x)) ((-1) / (2 * Real.sqrt (1 - t))) t :=
        h1.sqrt hpos.ne'
      have h3 : HasDerivAt G0 (G0' t) t := hasDerivAt_G0 (abs_lt.mpr ht)
      refine (h2.mul h3).congr_deriv ?_
      have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt hpos.le
      have hsp : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr hpos
      have ho := hode t ht
      field_simp [hsp.ne']
      rw [hsq]
      linarith [ho]
    have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have heq : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Ioo (-1 : ℝ) 1,
        Real.sqrt (1 - x) * G0 x = Real.sqrt (1 - y) * G0 y :=
      fun x hx y hy => (convex_Ioo (-1 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [fderivWithin_of_isOpen isOpen_Ioo ht, (hd t ht).hasFDerivAt.fderiv]
          ext; simp) hx hy
    intro t ht
    rw [heq t ht 0 h0]
    simp only [sub_zero, Real.sqrt_one, one_mul, G0]
    rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
    simp [c_zero]
  have hpos : 0 < 1 - u := by linarith [(abs_lt.mp hu).2]
  have hc := hconst u (abs_lt.mp hu)
  change Real.sqrt (1 - u) * (∑' n : ℕ, c n * u ^ n) = 1 at hc
  have hsp : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr hpos
  field_simp [hsp.ne']
  linarith

lemma prod_odd_div_even (n : ℕ) :
    (∏ i ∈ Finset.range n, ((2 * i + 1 : ℝ) / (2 * i + 2))) = c n := by
  induction n with
  | zero => simp [c_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h := c_succ n
    have hne : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hne]
    linarith

lemma integral_sin_pow_two_mul_half_pi (n : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * n) = (Real.pi / 2) * c n := by
  have hpi := integral_sin_pow_even n
  rw [prod_odd_div_even] at hpi
  have hcont : Continuous (fun θ : ℝ => Real.sin θ ^ (2 * n)) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := Real.pi / 2) (c := Real.pi)
    (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ => Real.sin θ ^ (2 * n)) Real.pi (a := 0) (b := Real.pi / 2)
  have hsimp : (fun θ => Real.sin (Real.pi - θ) ^ (2 * n)) = (fun θ => Real.sin θ ^ (2 * n)) := by
    ext θ; rw [Real.sin_pi_sub]
  rw [hsimp, sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
  linarith

noncomputable def Y (m : ℝ) : ℝ := ∑' n : ℕ, c n ^ 2 * m ^ n
noncomputable def Y1 (m : ℝ) : ℝ := ∑' n : ℕ, c (n + 1) ^ 2 * ((n : ℝ) + 1) * m ^ n
noncomputable def Y2 (m : ℝ) : ℝ := ∑' n : ℕ, c (n + 2) ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1) * m ^ n
noncomputable def Y3 (m : ℝ) : ℝ := ∑' n : ℕ, c (n + 3) ^ 2 * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * m ^ n

lemma ellK_eq_half_pi_mul_Y {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - m * Real.sin θ ^ 2)) =
      (Real.pi / 2) * Y m := by
  have hrew : ∀ θ ∈ Set.uIoc (0 : ℝ) (Real.pi / 2),
      1 / Real.sqrt (1 - m * Real.sin θ ^ 2) = ∑' n : ℕ, c n * (m * Real.sin θ ^ 2) ^ n := by
    intro θ _
    have hlt : |m * Real.sin θ ^ 2| < 1 := by
      rw [abs_of_nonneg (mul_nonneg hm0 (sq_nonneg _))]
      calc m * Real.sin θ ^ 2 ≤ m * 1 := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one θ) hm0
        _ < 1 := by linarith
    exact inv_sqrt_one_sub_eq_tsum hlt
  rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hrew)]
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioc (0 : ℝ) (Real.pi / 2)))
    (F := fun n θ => c n * (m * Real.sin θ ^ 2) ^ n) ?_ ?_
  · rw [← hswap]
    have hterm : ∀ n : ℕ, (∫ θ in Ioc (0 : ℝ) (Real.pi / 2), c n * (m * Real.sin θ ^ 2) ^ n) =
        (Real.pi / 2) * (c n ^ 2 * m ^ n) := by
      intro n
      have heq : (fun θ => c n * (m * Real.sin θ ^ 2) ^ n) =
          (fun θ => (c n * m ^ n) * Real.sin θ ^ (2 * n)) := by
        ext θ; rw [mul_pow, ← pow_mul]; ring
      rw [heq, integral_const_mul, ← intervalIntegral.integral_of_le (by positivity),
          integral_sin_pow_two_mul_half_pi]
      ring
    simp_rw [hterm]
    rw [tsum_mul_left, Y]
  · intro n
    have hc : Continuous (fun θ : ℝ => c n * (m * Real.sin θ ^ 2) ^ n) := by fun_prop
    exact hc.integrableOn_Ioc
  · have hbound : ∀ n : ℕ, (∫ θ in Ioc (0 : ℝ) (Real.pi / 2), ‖c n * (m * Real.sin θ ^ 2) ^ n‖) ≤
        (Real.pi / 2) * m ^ n := by
      intro n
      have hle : ∀ θ ∈ Ioc (0 : ℝ) (Real.pi / 2),
          ‖c n * (m * Real.sin θ ^ 2) ^ n‖ ≤ m ^ n := by
        intro θ _
        rw [Real.norm_of_nonneg (mul_nonneg (c_pos n).le (pow_nonneg (mul_nonneg hm0 (sq_nonneg _)) n))]
        calc c n * (m * Real.sin θ ^ 2) ^ n
            ≤ 1 * (m * 1) ^ n := by
              gcongr
              · exact c_le_one n
              · exact Real.sin_sq_le_one θ
          _ = m ^ n := by simp
      calc (∫ θ in Ioc (0 : ℝ) (Real.pi / 2), ‖c n * (m * Real.sin θ ^ 2) ^ n‖)
          ≤ ∫ _ in Ioc (0 : ℝ) (Real.pi / 2), m ^ n :=
            setIntegral_mono_on (Continuous.integrableOn_Ioc (by fun_prop))
              (integrableOn_const (by simp)) measurableSet_Ioc hle
        _ = (Real.pi / 2) * m ^ n := by
            simp [sub_zero, max_eq_left (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    exact Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) hbound
      ((summable_geometric_of_lt_one hm0 hm1).mul_left _)

/-! ### Derivatives and 2nd-order Picard-Fuchs ODE for `Y` -/

lemma c_sq_le_one (n : ℕ) : c n ^ 2 ≤ 1 := by
  have := c_le_one n; have := (c_pos n).le; nlinarith

lemma c_cube_le_one (n : ℕ) : c n ^ 3 ≤ 1 := by
  have h1 := c_le_one n; have h0 := (c_pos n).le; have h2 := c_sq_le_one n; nlinarith

lemma hasDerivAt_Y {m : ℝ} (hm : |m| < 1) : HasDerivAt Y (Y1 m) m :=
  hasDerivAt_powerSeries (C := 1) (d := 0) (fun n => by
    rw [abs_of_nonneg (sq_nonneg _)]; simpa using c_sq_le_one n) hm

lemma hasDerivAt_Y1 {m : ℝ} (hm : |m| < 1) : HasDerivAt Y1 (Y2 m) m := by
  have hd := hasDerivAt_powerSeries (a := fun n => c (n + 1) ^ 2 * ((n : ℝ) + 1)) (C := 1) (d := 1)
    (fun n => by
      rw [abs_of_nonneg (by positivity [c_pos (n + 1)])]
      have hsq := c_sq_le_one (n + 1); nlinarith) hm
  refine hd.congr_deriv ?_
  simp only [Y2]; congr 1; ext n; push_cast; ring

lemma hasDerivAt_Y2 {m : ℝ} (hm : |m| < 1) : HasDerivAt Y2 (Y3 m) m := by
  have hd := hasDerivAt_powerSeries (a := fun n => c (n + 2) ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1))
    (C := 2) (d := 2) (fun n => by
      rw [abs_of_nonneg (by positivity [c_pos (n + 2)])]
      have hsq := c_sq_le_one (n + 2); nlinarith) hm
  refine hd.congr_deriv ?_
  simp only [Y3]; congr 1; ext n; push_cast; ring

lemma Y_ode {m : ℝ} (hm : |m| < 1) :
    m * (1 - m) * Y2 m + (1 - 2 * m) * Y1 m - (1 / 4 : ℝ) * Y m = 0 := by
  have hs0 : Summable (fun n : ℕ => c n ^ 2 * m ^ n) :=
    summable_poly_bound (C := 1) (d := 0) (fun n => by
      rw [abs_of_nonneg (sq_nonneg _)]; simpa using c_sq_le_one n) hm
  have hs1 : Summable (fun n : ℕ => (c (n + 1) ^ 2 * ((n : ℝ) + 1)) * m ^ n) :=
    summable_poly_bound (C := 1) (d := 1) (fun n => by
      rw [abs_of_nonneg (by positivity)]; have hsq := c_sq_le_one (n + 1); nlinarith) hm
  have hs_n1 : Summable (fun n : ℕ => (c n ^ 2 * (n : ℝ)) * m ^ n) :=
    summable_poly_bound (C := 1) (d := 1) (fun n => by
      rw [abs_of_nonneg (by positivity)]; have hsq := c_sq_le_one n; nlinarith) hm
  have hs_n2 : Summable (fun n : ℕ => (c n ^ 2 * ((n : ℝ) * ((n : ℝ) - 1))) * m ^ n) :=
    summable_poly_bound (C := 1) (d := 2) (fun n => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have h1 := c_sq_le_one n
      have h2 : |(n : ℝ) * ((n : ℝ) - 1)| ≤ ((n : ℝ) + 1) ^ 2 := by
        cases n with
        | zero => norm_num
        | succ k =>
          rw [abs_of_nonneg (by push_cast; nlinarith)]; push_cast; nlinarith
      nlinarith [abs_nonneg ((n : ℝ) * ((n : ℝ) - 1))]) hm
  have hs_s2 : Summable (fun n : ℕ => (c (n + 1) ^ 2 * (((n : ℝ) + 1) * (n : ℝ))) * m ^ n) :=
    summable_poly_bound (C := 1) (d := 2) (fun n => by
      rw [abs_of_nonneg (by positivity)]
      have h1 := c_sq_le_one (n + 1)
      have h2 : ((n : ℝ) + 1) * (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith) hm
  have hmY1 : m * Y1 m = ∑' n : ℕ, (c n ^ 2 * (n : ℝ)) * m ^ n := by
    have h := tsum_shift_mul hs_n1
    simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
    exact h
  have hmY2 : m * Y2 m = ∑' n : ℕ, (c (n + 1) ^ 2 * (((n : ℝ) + 1) * (n : ℝ))) * m ^ n := by
    have h := tsum_shift_mul hs_s2
    simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
    have heq : Y2 m = ∑' n : ℕ, (c (n + 1 + 1) ^ 2 * (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1))) * m ^ n := by
      simp only [Y2]; congr 1; ext n; ring
    rw [heq]; exact h
  have hm2Y2 : m ^ 2 * Y2 m = ∑' n : ℕ, (c n ^ 2 * ((n : ℝ) * ((n : ℝ) - 1))) * m ^ n := by
    have h := tsum_shift_mul hs_n2
    simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
    rw [pow_two, mul_assoc, hmY2]
    exact h
  have hlhs : m * (1 - m) * Y2 m + (1 - 2 * m) * Y1 m - (1 / 4 : ℝ) * Y m =
      (m * Y2 m + Y1 m) - (m ^ 2 * Y2 m + 2 * (m * Y1 m) + (1 / 4 : ℝ) * Y m) := by ring
  rw [hlhs, hmY2, hm2Y2, hmY1]
  simp only [Y1, Y]
  rw [← tsum_mul_left, ← tsum_mul_left, ← hs_s2.tsum_add hs1, ← hs_n2.tsum_add (hs_n1.mul_left 2),
      ← (hs_n2.add (hs_n1.mul_left 2)).tsum_add (hs0.mul_left (1 / 4 : ℝ)),
      ← (hs_s2.add hs1).tsum_sub ((hs_n2.add (hs_n1.mul_left 2)).add (hs0.mul_left (1 / 4 : ℝ)))]
  convert tsum_zero with n
  have hrec := c_succ n
  have hsq : (((n : ℝ) + 1) * c (n + 1)) ^ 2 = (((n : ℝ) + 1 / 2) * c n) ^ 2 := by rw [hrec]
  linear_combination (m ^ n) * hsq

/-! ### Power series `A(z)`, `B(z)` and the 3rd-order ODE `L3` -/

noncomputable def L3 (z f0 f1 f2 f3 : ℝ) : ℝ :=
  let t1 := z * f1
  let t2 := z ^ 2 * f2 + z * f1
  let t3 := z ^ 3 * f3 + 3 * z ^ 2 * f2 + z * f1
  t3 - z * (t3 + (3 / 2 : ℝ) * t2 + (3 / 4 : ℝ) * t1 + (1 / 8 : ℝ) * f0)

noncomputable def A (z : ℝ) : ℝ := ∑' n : ℕ, c n ^ 3 * z ^ n
noncomputable def A1 (z : ℝ) : ℝ := ∑' n : ℕ, c (n + 1) ^ 3 * ((n : ℝ) + 1) * z ^ n
noncomputable def A2 (z : ℝ) : ℝ := ∑' n : ℕ, c (n + 2) ^ 3 * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n
noncomputable def A3 (z : ℝ) : ℝ := ∑' n : ℕ, c (n + 3) ^ 3 * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n

noncomputable def B (z : ℝ) : ℝ := ∑' n : ℕ, hdiff n * c n ^ 3 * z ^ n
noncomputable def B1 (z : ℝ) : ℝ := ∑' n : ℕ, hdiff (n + 1) * c (n + 1) ^ 3 * ((n : ℝ) + 1) * z ^ n
noncomputable def B2 (z : ℝ) : ℝ := ∑' n : ℕ, hdiff (n + 2) * c (n + 2) ^ 3 * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n
noncomputable def B3 (z : ℝ) : ℝ := ∑' n : ℕ, hdiff (n + 3) * c (n + 3) ^ 3 * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n

lemma hasDerivAt_A {z : ℝ} (hz : |z| < 1) : HasDerivAt A (A1 z) z :=
  hasDerivAt_powerSeries (C := 1) (d := 0) (fun n => by
    rw [abs_of_nonneg (pow_nonneg (c_pos n).le 3)]; simpa using c_cube_le_one n) hz

lemma hasDerivAt_A1 {z : ℝ} (hz : |z| < 1) : HasDerivAt A1 (A2 z) z := by
  have hd := hasDerivAt_powerSeries (a := fun n => c (n + 1) ^ 3 * ((n : ℝ) + 1)) (C := 1) (d := 1)
    (fun n => by
      rw [abs_of_nonneg (by positivity [c_pos (n + 1)])]
      have := c_cube_le_one (n + 1); nlinarith) hz
  refine hd.congr_deriv ?_; simp only [A2]; congr 1; ext n; push_cast; ring

lemma hasDerivAt_A2 {z : ℝ} (hz : |z| < 1) : HasDerivAt A2 (A3 z) z := by
  have hd := hasDerivAt_powerSeries (a := fun n => c (n + 2) ^ 3 * ((n : ℝ) + 2) * ((n : ℝ) + 1))
    (C := 2) (d := 2) (fun n => by
      rw [abs_of_nonneg (by positivity [c_pos (n + 2)])]
      have := c_cube_le_one (n + 2); nlinarith) hz
  refine hd.congr_deriv ?_; simp only [A3]; congr 1; ext n; push_cast; ring

lemma hasDerivAt_B {z : ℝ} (hz : |z| < 1) : HasDerivAt B (B1 z) z :=
  hasDerivAt_powerSeries (C := 1) (d := 1) (fun n => by
    rw [abs_of_nonneg (mul_nonneg (hdiff_nonneg n) (pow_nonneg (c_pos n).le 3))]
    have h1 := hdiff_le n; have h2 := c_cube_le_one n; have h0 := hdiff_nonneg n
    nlinarith) hz

lemma hasDerivAt_B1 {z : ℝ} (hz : |z| < 1) : HasDerivAt B1 (B2 z) z := by
  have hd := hasDerivAt_powerSeries (a := fun n => hdiff (n + 1) * c (n + 1) ^ 3 * ((n : ℝ) + 1))
    (C := 1) (d := 2) (fun n => by
      rw [abs_of_nonneg (by positivity [hdiff_nonneg (n + 1), c_pos (n + 1)])]
      have h1 : hdiff (n + 1) ≤ (n : ℝ) + 1 := by simpa using hdiff_le (n + 1)
      have h2 := c_cube_le_one (n + 1); have h0 := hdiff_nonneg (n + 1)
      have hc : hdiff (n + 1) * c (n + 1) ^ 3 ≤ (n : ℝ) + 1 := by nlinarith
      nlinarith) hz
  refine hd.congr_deriv ?_; simp only [B2]; congr 1; ext n; push_cast; ring

lemma hasDerivAt_B2 {z : ℝ} (hz : |z| < 1) : HasDerivAt B2 (B3 z) z := by
  have hd := hasDerivAt_powerSeries
    (a := fun n => hdiff (n + 2) * c (n + 2) ^ 3 * ((n : ℝ) + 2) * ((n : ℝ) + 1))
    (C := 4) (d := 3) (fun n => by
      rw [abs_of_nonneg (by positivity [hdiff_nonneg (n + 2), c_pos (n + 2)])]
      have h1 : hdiff (n + 2) ≤ (n : ℝ) + 2 := by simpa using hdiff_le (n + 2)
      have h2 := c_cube_le_one (n + 2); have h0 := hdiff_nonneg (n + 2)
      have hc : hdiff (n + 2) * c (n + 2) ^ 3 ≤ (n : ℝ) + 2 := by nlinarith
      nlinarith [sq_nonneg ((n : ℝ) + 1)]) hz
  refine hd.congr_deriv ?_; simp only [B3]; congr 1; ext n; push_cast; ring

lemma theta_powerSeries {a : ℕ → ℝ} {C : ℝ} {d : ℕ}
    (ha : ∀ n, |a n| ≤ C * ((n : ℝ) + 1) ^ d) {z : ℝ} (hz : |z| < 1) :
    let F1 := ∑' n : ℕ, a (n + 1) * ((n : ℝ) + 1) * z ^ n
    let F2 := ∑' n : ℕ, a (n + 2) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n
    let F3 := ∑' n : ℕ, a (n + 3) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n
    z * F1 = (∑' n : ℕ, a n * (n : ℝ) * z ^ n) ∧
    z ^ 2 * F2 + z * F1 = (∑' n : ℕ, a n * (n : ℝ) ^ 2 * z ^ n) ∧
    z ^ 3 * F3 + 3 * z ^ 2 * F2 + z * F1 = (∑' n : ℕ, a n * (n : ℝ) ^ 3 * z ^ n) := by
  have hC : 0 ≤ C := by
    have h0 := ha 0; simp at h0; exact le_trans (abs_nonneg _) h0
  have hbound : ∀ (p : ℕ), Summable (fun n : ℕ => (a n * (n : ℝ) ^ p) * z ^ n) := fun p =>
    summable_poly_bound (C := C) (d := d + p) (fun n => by
      rw [abs_mul, abs_pow, Nat.abs_cast, pow_add]
      have h1 := ha n
      have h2 : (n : ℝ) ^ p ≤ ((n : ℝ) + 1) ^ p := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) p
      calc |a n| * (n : ℝ) ^ p ≤ (C * ((n : ℝ) + 1) ^ d) * ((n : ℝ) + 1) ^ p := by gcongr
        _ = C * (((n : ℝ) + 1) ^ d * ((n : ℝ) + 1) ^ p) := by ring) hz
  have hs1 : Summable (fun n : ℕ => (a n * (n : ℝ)) * z ^ n) := by simpa using hbound 1
  have hs2 : Summable (fun n : ℕ => (a n * ((n : ℝ) * ((n : ℝ) - 1))) * z ^ n) := by
    exact ((hbound 2).sub hs1).congr (fun n => by ring)
  have hs3 : Summable (fun n : ℕ => (a n * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) * z ^ n) := by
    exact (((hbound 3).sub ((hbound 2).mul_left 3)).add (hs1.mul_left 2)).congr (fun n => by ring)
  have ha_shift : ∀ (k n : ℕ), |a (n + k)| ≤ C * ((k : ℝ) + 1) ^ d * ((n : ℝ) + 1) ^ d := by
    intro k n
    have h1 := ha (n + k)
    rw [show ((n + k : ℕ) : ℝ) + 1 = (n : ℝ) + ((k : ℝ) + 1) by push_cast; ring] at h1
    have hle : (n : ℝ) + ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) * ((n : ℝ) + 1) := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hpow : ((n : ℝ) + ((k : ℝ) + 1)) ^ d ≤ (((k : ℝ) + 1) * ((n : ℝ) + 1)) ^ d :=
      pow_le_pow_left₀ (by positivity) hle d
    rw [mul_pow] at hpow
    calc |a (n + k)| ≤ C * ((n : ℝ) + ((k : ℝ) + 1)) ^ d := h1
      _ ≤ C * (((k : ℝ) + 1) ^ d * ((n : ℝ) + 1) ^ d) := mul_le_mul_of_nonneg_left hpow hC
      _ = C * ((k : ℝ) + 1) ^ d * ((n : ℝ) + 1) ^ d := by ring
  have hs2_shift : Summable (fun n : ℕ => (a (n + 1) * (((n : ℝ) + 1) * (n : ℝ))) * z ^ n) := by
    refine summable_poly_bound (C := C * (2 : ℝ) ^ d) (d := d + 2) (fun n => by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((n : ℝ) + 1) * (n : ℝ) by positivity)]
      have h1 : |a (n + 1)| ≤ C * (2 : ℝ) ^ d * ((n : ℝ) + 1) ^ d := by
        have := ha_shift 1 n; norm_num at this; exact this
      have h3 : ((n : ℝ) + 1) * (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      rw [pow_add]
      calc |a (n + 1)| * (((n : ℝ) + 1) * (n : ℝ))
          ≤ (C * (2 : ℝ) ^ d * ((n : ℝ) + 1) ^ d) * ((n : ℝ) + 1) ^ 2 := by gcongr
        _ = C * (2 : ℝ) ^ d * (((n : ℝ) + 1) ^ d * ((n : ℝ) + 1) ^ 2) := by ring) hz
  have hs3_s1 : Summable (fun n : ℕ => (a (n + 1) * (((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1))) * z ^ n) := by
    refine summable_poly_bound (C := C * (2 : ℝ) ^ d) (d := d + 3) (fun n => by
      rw [abs_mul]
      have h1 : |a (n + 1)| ≤ C * (2 : ℝ) ^ d * ((n : ℝ) + 1) ^ d := by
        have := ha_shift 1 n; norm_num at this; exact this
      have h3 : |((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1)| ≤ ((n : ℝ) + 1) ^ 3 := by
        cases n with
        | zero => norm_num
        | succ k =>
          have hsub : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
          rw [hsub, abs_of_nonneg (by positivity)]
          push_cast; nlinarith [sq_nonneg (k : ℝ)]
      rw [pow_add]
      calc |a (n + 1)| * |((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1)|
          ≤ (C * (2 : ℝ) ^ d * ((n : ℝ) + 1) ^ d) * ((n : ℝ) + 1) ^ 3 :=
            mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
        _ = C * (2 : ℝ) ^ d * (((n : ℝ) + 1) ^ d * ((n : ℝ) + 1) ^ 3) := by ring) hz
  have hs3_s2 : Summable (fun n : ℕ => (a (n + 2) * (((n : ℝ) + 2) * ((n : ℝ) + 1) * (n : ℝ))) * z ^ n) := by
    refine summable_poly_bound (C := C * (3 : ℝ) ^ d * 2) (d := d + 3) (fun n => by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n : ℝ) by positivity)]
      have h1 : |a (n + 2)| ≤ C * (3 : ℝ) ^ d * ((n : ℝ) + 1) ^ d := by
        have := ha_shift 2 n; norm_num at this; exact this
      have h3 : ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ 3 := by
        nlinarith [sq_nonneg (n : ℝ)]
      rw [pow_add]
      calc |a (n + 2)| * (((n : ℝ) + 2) * ((n : ℝ) + 1) * (n : ℝ))
          ≤ (C * (3 : ℝ) ^ d * ((n : ℝ) + 1) ^ d) * (2 * ((n : ℝ) + 1) ^ 3) :=
            mul_le_mul h1 h3 (by positivity) (by positivity)
        _ = C * (3 : ℝ) ^ d * 2 * (((n : ℝ) + 1) ^ d * ((n : ℝ) + 1) ^ 3) := by ring) hz
  have ht1 : z * (∑' n : ℕ, a (n + 1) * ((n : ℝ) + 1) * z ^ n) = ∑' n : ℕ, a n * (n : ℝ) * z ^ n := by
    have h := tsum_shift_mul hs1
    simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
    exact h
  have ht2_raw : z ^ 2 * (∑' n : ℕ, a (n + 2) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n) =
      ∑' n : ℕ, (a n * ((n : ℝ) * ((n : ℝ) - 1))) * z ^ n := by
    have h1 := tsum_shift_mul hs2_shift
    simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h1
    have h2 := tsum_shift_mul hs2
    simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h2
    rw [pow_two, mul_assoc]
    have heq : (∑' n : ℕ, a (n + 2) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n) =
        ∑' n : ℕ, a (n + 1 + 1) * (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1)) * z ^ n := by
      congr 1; ext n; ring
    rw [heq, h1, h2]
  have ht3_raw : z ^ 3 * (∑' n : ℕ, a (n + 3) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n) =
      ∑' n : ℕ, (a n * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) * z ^ n := by
    have h1 := tsum_shift_mul hs3_s2
    simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h1
    have h2 := tsum_shift_mul hs3_s1
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h2
    have h3 := tsum_shift_mul hs3
    simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h3
    have hstep1 : z * (∑' n : ℕ, a (n + 3) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n) =
        ∑' n : ℕ, (a (n + 2) * (((n : ℝ) + 2) * ((n : ℝ) + 1) * (n : ℝ))) * z ^ n := by
      rw [show (∑' n : ℕ, a (n + 3) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n) =
          ∑' n : ℕ, a (n + 1 + 2) * (((n : ℝ) + 1 + 2) * ((n : ℝ) + 1 + 1) * ((n : ℝ) + 1)) * z ^ n by
            congr 1; ext n; ring]
      exact h1
    have hstep2 : z * (∑' n : ℕ, (a (n + 2) * (((n : ℝ) + 2) * ((n : ℝ) + 1) * (n : ℝ))) * z ^ n) =
        ∑' n : ℕ, (a (n + 1) * (((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1))) * z ^ n := by
      rw [show (∑' n : ℕ, (a (n + 2) * (((n : ℝ) + 2) * ((n : ℝ) + 1) * (n : ℝ))) * z ^ n) =
          ∑' n : ℕ, a (n + 1 + 1) * (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1) * (n : ℝ)) * z ^ n by
            congr 1; ext n; ring]
      exact h2
    have hstep3 : z * (∑' n : ℕ, (a (n + 1) * (((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1))) * z ^ n) =
        ∑' n : ℕ, (a n * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) * z ^ n := by
      rw [show (∑' n : ℕ, (a (n + 1) * (((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1))) * z ^ n) =
          ∑' n : ℕ, a (n + 1) * (((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) + 1 - 2)) * z ^ n by
            congr 1; ext n; ring]
      exact h3
    calc z ^ 3 * (∑' n : ℕ, a (n + 3) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n)
        = z * (z * (z * (∑' n : ℕ, a (n + 3) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n))) := by ring
      _ = _ := by rw [hstep1, hstep2, hstep3]
  refine ⟨ht1, ?_, ?_⟩
  · rw [ht2_raw, ht1, ← hs2.tsum_add hs1]
    congr 1; ext n; ring
  · rw [ht3_raw, mul_assoc 3, ht2_raw, ht1, ← tsum_mul_left, ← hs3.tsum_add (hs2.mul_left 3),
        ← (hs3.add (hs2.mul_left 3)).tsum_add hs1]
    congr 1; ext n; ring

lemma L3_powerSeries {a : ℕ → ℝ} {C : ℝ} {d : ℕ}
    (ha : ∀ n, |a n| ≤ C * ((n : ℝ) + 1) ^ d) {z : ℝ} (hz : |z| < 1) :
    let F0 := ∑' n : ℕ, a n * z ^ n
    let F1 := ∑' n : ℕ, a (n + 1) * ((n : ℝ) + 1) * z ^ n
    let F2 := ∑' n : ℕ, a (n + 2) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n
    let F3 := ∑' n : ℕ, a (n + 3) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n
    L3 z F0 F1 F2 F3 =
      ∑' n : ℕ, (((n : ℝ) + 1) ^ 3 * a (n + 1) - ((n : ℝ) + 1 / 2) ^ 3 * a n) * z ^ (n + 1) := by
  dsimp only [L3]
  obtain ⟨ht1, ht2, ht3⟩ := theta_powerSeries ha hz
  rw [ht3, ht2, ht1]
  have hC : 0 ≤ C := by have h0 := ha 0; simp at h0; exact le_trans (abs_nonneg _) h0
  have hbound : ∀ (p : ℕ), Summable (fun n : ℕ => a n * (n : ℝ) ^ p * z ^ n) := fun p =>
    summable_poly_bound (C := C) (d := d + p) (fun n => by
      rw [abs_mul, abs_pow, Nat.abs_cast, pow_add]
      have h1 := ha n
      have h2 : (n : ℝ) ^ p ≤ ((n : ℝ) + 1) ^ p := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) p
      calc |a n| * (n : ℝ) ^ p ≤ (C * ((n : ℝ) + 1) ^ d) * ((n : ℝ) + 1) ^ p := by gcongr
        _ = C * (((n : ℝ) + 1) ^ d * ((n : ℝ) + 1) ^ p) := by ring) hz
  have hs0 : Summable (fun n : ℕ => a n * z ^ n) := by simpa using hbound 0
  have hs1 : Summable (fun n : ℕ => a n * (n : ℝ) * z ^ n) := by simpa using hbound 1
  have hs2 := hbound 2
  have hs3 := hbound 3
  have hrhs_comb : (∑' n : ℕ, a n * (n : ℝ) ^ 3 * z ^ n) +
      (3 / 2 : ℝ) * (∑' n : ℕ, a n * (n : ℝ) ^ 2 * z ^ n) +
      (3 / 4 : ℝ) * (∑' n : ℕ, a n * (n : ℝ) * z ^ n) +
      (1 / 8 : ℝ) * (∑' n : ℕ, a n * z ^ n) =
      ∑' n : ℕ, (((n : ℝ) + 1 / 2) ^ 3 * a n) * z ^ n := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← hs3.tsum_add (hs2.mul_left (3 / 2 : ℝ)),
        ← (hs3.add (hs2.mul_left (3 / 2 : ℝ))).tsum_add (hs1.mul_left (3 / 4 : ℝ)),
        ← ((hs3.add (hs2.mul_left (3 / 2 : ℝ))).add (hs1.mul_left (3 / 4 : ℝ))).tsum_add (hs0.mul_left (1 / 8 : ℝ))]
    congr 1; ext n; ring
  rw [hrhs_comb, ← tsum_mul_left]
  have hs_half : Summable (fun n : ℕ => (((n : ℝ) + 1 / 2) ^ 3 * a n) * z ^ (n + 1)) := by
    have h := (((hs3.add (hs2.mul_left (3 / 2 : ℝ))).add (hs1.mul_left (3 / 4 : ℝ))).add (hs0.mul_left (1 / 8 : ℝ))).mul_left z
    refine h.congr (fun n => by rw [pow_succ]; ring)
  have hs3_shift : (∑' n : ℕ, a n * (n : ℝ) ^ 3 * z ^ n) =
      ∑' n : ℕ, (((n : ℝ) + 1) ^ 3 * a (n + 1)) * z ^ (n + 1) := by
    rw [hs3.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul, zero_add]
    congr 1; ext n; push_cast; ring
  have hs3_s : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 3 * a (n + 1)) * z ^ (n + 1)) := by
    have h := (summable_nat_add_iff 1).mpr hs3
    refine h.congr (fun n => by push_cast; ring)
  have hmulz : (∑' n : ℕ, z * ((((n : ℝ) + 1 / 2) ^ 3 * a n) * z ^ n)) =
      ∑' n : ℕ, (((n : ℝ) + 1 / 2) ^ 3 * a n) * z ^ (n + 1) := by
    congr 1; ext n; rw [pow_succ]; ring
  rw [hs3_shift, hmulz, ← hs3_s.tsum_sub hs_half]
  congr 1; ext n; ring

lemma L3_A {z : ℝ} (hz : |z| < 1) : L3 z (A z) (A1 z) (A2 z) (A3 z) = 0 := by
  have h := L3_powerSeries (a := fun n => c n ^ 3) (C := 1) (d := 0) (fun n => by
    rw [abs_of_nonneg (pow_nonneg (c_pos n).le 3)]; simpa using c_cube_le_one n) hz
  rw [show A z = ∑' n : ℕ, c n ^ 3 * z ^ n from rfl,
      show A1 z = ∑' n : ℕ, c (n + 1) ^ 3 * ((n : ℝ) + 1) * z ^ n from rfl,
      show A2 z = ∑' n : ℕ, c (n + 2) ^ 3 * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n from rfl,
      show A3 z = ∑' n : ℕ, c (n + 3) ^ 3 * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n from rfl,
      h]
  convert tsum_zero with n
  have hrec := c_succ n
  have hcub : (((n : ℝ) + 1) * c (n + 1)) ^ 3 = (((n : ℝ) + 1 / 2) * c n) ^ 3 := by rw [hrec]
  linear_combination (z ^ (n + 1)) * hcub

/-! ### The logarithmic Frobenius solution `F(z) = A(z) * log z + 6 * B(z)` satisfies `L3[F] = 0` -/

set_option maxHeartbeats 800000 in
lemma L3_A_log_add_six_B {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    let F0 := A z * Real.log z + 6 * B z
    let F1 := A1 z * Real.log z + A z / z + 6 * B1 z
    let F2 := A2 z * Real.log z + 2 * A1 z / z - A z / z ^ 2 + 6 * B2 z
    let F3 := A3 z * Real.log z + 3 * A2 z / z - 3 * A1 z / z ^ 2 + 2 * A z / z ^ 3 + 6 * B3 z
    L3 z F0 F1 F2 F3 = 0 := by
  have hza : |z| < 1 := abs_lt.mpr ⟨by linarith, hz1⟩
  have hLA := L3_A hza
  have hLB := L3_powerSeries (a := fun n => hdiff n * c n ^ 3) (C := 1) (d := 1) (fun n => by
    rw [abs_of_nonneg (mul_nonneg (hdiff_nonneg n) (pow_nonneg (c_pos n).le 3))]
    have h1 := hdiff_le n; have h2 := c_cube_le_one n; have h0 := hdiff_nonneg n; nlinarith) hza
  obtain ⟨ht1, ht2, _⟩ := theta_powerSeries (a := fun n => c n ^ 3) (C := 1) (d := 0) (fun n => by
    rw [abs_of_nonneg (pow_nonneg (c_pos n).le 3)]; simpa using c_cube_le_one n) hza
  have halg : L3 z (A z * Real.log z + 6 * B z)
      (A1 z * Real.log z + A z / z + 6 * B1 z)
      (A2 z * Real.log z + 2 * A1 z / z - A z / z ^ 2 + 6 * B2 z)
      (A3 z * Real.log z + 3 * A2 z / z - 3 * A1 z / z ^ 2 + 2 * A z / z ^ 3 + 6 * B3 z) =
      Real.log z * L3 z (A z) (A1 z) (A2 z) (A3 z) +
      6 * L3 z (B z) (B1 z) (B2 z) (B3 z) +
      3 * ((z ^ 2 * A2 z + z * A1 z) - z * ((z ^ 2 * A2 z + z * A1 z) + (z * A1 z) + (1 / 4 : ℝ) * A z)) := by
    simp only [L3]
    field_simp [hz0.ne']
    ring
  dsimp only
  rw [halg, hLA, mul_zero, zero_add]
  have hs0 : Summable (fun n : ℕ => c n ^ 3 * z ^ n) :=
    summable_poly_bound (C := 1) (d := 0) (fun n => by
      rw [abs_of_nonneg (pow_nonneg (c_pos n).le 3)]; simpa using c_cube_le_one n) hza
  have hs1 : Summable (fun n : ℕ => (c n ^ 3 * (n : ℝ)) * z ^ n) :=
    summable_poly_bound (C := 1) (d := 1) (fun n => by
      rw [abs_of_nonneg (by positivity [c_pos n])]; have := c_cube_le_one n; nlinarith) hza
  have hs2 : Summable (fun n : ℕ => (c n ^ 3 * (n : ℝ) ^ 2) * z ^ n) :=
    summable_poly_bound (C := 1) (d := 2) (fun n => by
      rw [abs_of_nonneg (by positivity [c_pos n])]
      have h1 := c_cube_le_one n
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h2 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (n : ℝ)]) hza
  have hmid : (z ^ 2 * A2 z + z * A1 z) - z * ((z ^ 2 * A2 z + z * A1 z) + (z * A1 z) + (1 / 4 : ℝ) * A z) =
      ∑' n : ℕ, (((n : ℝ) + 1) ^ 2 * c (n + 1) ^ 3 - ((n : ℝ) + 1 / 2) ^ 2 * c n ^ 3) * z ^ (n + 1) := by
    rw [show A z = ∑' n : ℕ, c n ^ 3 * z ^ n from rfl,
        show A1 z = ∑' n : ℕ, c (n + 1) ^ 3 * ((n : ℝ) + 1) * z ^ n from rfl,
        show A2 z = ∑' n : ℕ, c (n + 2) ^ 3 * ((n : ℝ) + 2) * ((n : ℝ) + 1) * z ^ n from rfl]
    rw [ht2, ht1]
    have hcomb : (∑' n : ℕ, c n ^ 3 * (n : ℝ) ^ 2 * z ^ n) + (∑' n : ℕ, c n ^ 3 * (n : ℝ) * z ^ n) +
        (1 / 4 : ℝ) * (∑' n : ℕ, c n ^ 3 * z ^ n) =
        ∑' n : ℕ, (((n : ℝ) + 1 / 2) ^ 2 * c n ^ 3) * z ^ n := by
      rw [← tsum_mul_left, ← hs2.tsum_add hs1, ← (hs2.add hs1).tsum_add (hs0.mul_left (1 / 4 : ℝ))]
      congr 1; ext n; ring
    rw [hcomb, ← tsum_mul_left]
    have hshift2 : (∑' n : ℕ, c n ^ 3 * (n : ℝ) ^ 2 * z ^ n) =
        ∑' n : ℕ, (((n : ℝ) + 1) ^ 2 * c (n + 1) ^ 3) * z ^ (n + 1) := by
      rw [hs2.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, zero_add]
      congr 1; ext n; push_cast; ring
    have hs2_s : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2 * c (n + 1) ^ 3) * z ^ (n + 1)) := by
      have h := (summable_nat_add_iff 1).mpr hs2
      refine h.congr (fun n => by push_cast; ring)
    have hs_h2 : Summable (fun n : ℕ => (((n : ℝ) + 1 / 2) ^ 2 * c n ^ 3) * z ^ (n + 1)) :=
      (((hs2.add hs1).add (hs0.mul_left (1 / 4 : ℝ))).mul_left z).congr (fun n => by rw [pow_succ]; ring)
    have hmulz : (∑' n : ℕ, z * ((((n : ℝ) + 1 / 2) ^ 2 * c n ^ 3) * z ^ n)) =
        ∑' n : ℕ, (((n : ℝ) + 1 / 2) ^ 2 * c n ^ 3) * z ^ (n + 1) := by
      congr 1; ext n; rw [pow_succ]; ring
    rw [hshift2, hmulz, ← hs2_s.tsum_sub hs_h2]
    congr 1; ext n; ring
  have hLB' : L3 z (B z) (B1 z) (B2 z) (B3 z) =
      ∑' n : ℕ, (((n : ℝ) + 1) ^ 3 * (hdiff (n + 1) * c (n + 1) ^ 3) -
        ((n : ℝ) + 1 / 2) ^ 3 * (hdiff n * c n ^ 3)) * z ^ (n + 1) := hLB
  rw [hLB', hmid, ← tsum_mul_left, ← tsum_mul_left]
  have hsB_term : Summable (fun n : ℕ => 6 * ((((n : ℝ) + 1) ^ 3 * (hdiff (n + 1) * c (n + 1) ^ 3) -
      ((n : ℝ) + 1 / 2) ^ 3 * (hdiff n * c n ^ 3)) * z ^ (n + 1))) := by
    have h1 := summable_poly_bound (C := 6) (d := 4) (a := fun n =>
      6 * (((n : ℝ) + 1) ^ 3 * (hdiff (n + 1) * c (n + 1) ^ 3) -
        ((n : ℝ) + 1 / 2) ^ 3 * (hdiff n * c n ^ 3))) (fun n => by
      have hhc1 : 0 ≤ hdiff (n + 1) * c (n + 1) ^ 3 := mul_nonneg (hdiff_nonneg _) (pow_nonneg (c_pos _).le 3)
      have hhc0 : 0 ≤ hdiff n * c n ^ 3 := mul_nonneg (hdiff_nonneg _) (pow_nonneg (c_pos _).le 3)
      have ha1 : 0 ≤ ((n : ℝ) + 1) ^ 3 * (hdiff (n + 1) * c (n + 1) ^ 3) := by positivity
      have ha2 : 0 ≤ ((n : ℝ) + 1 / 2) ^ 3 * (hdiff n * c n ^ 3) := by positivity
      have hb1 : ((n : ℝ) + 1) ^ 3 * (hdiff (n + 1) * c (n + 1) ^ 3) ≤ ((n : ℝ) + 1) ^ 4 := by
        have hh : hdiff (n + 1) ≤ (n : ℝ) + 1 := by simpa using hdiff_le (n + 1)
        have hc := c_cube_le_one (n + 1)
        have : hdiff (n + 1) * c (n + 1) ^ 3 ≤ (n : ℝ) + 1 := by nlinarith [hdiff_nonneg (n + 1)]
        calc ((n : ℝ) + 1) ^ 3 * (hdiff (n + 1) * c (n + 1) ^ 3)
            ≤ ((n : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) := by gcongr
          _ = ((n : ℝ) + 1) ^ 4 := by ring
      have hb2 : ((n : ℝ) + 1 / 2) ^ 3 * (hdiff n * c n ^ 3) ≤ ((n : ℝ) + 1) ^ 4 := by
        have hh := hdiff_le n; have hc := c_cube_le_one n
        have : hdiff n * c n ^ 3 ≤ (n : ℝ) + 1 := by nlinarith [hdiff_nonneg n]
        have hp : ((n : ℝ) + 1 / 2) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        calc ((n : ℝ) + 1 / 2) ^ 3 * (hdiff n * c n ^ 3)
            ≤ ((n : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) := mul_le_mul hp this hhc0 (by positivity)
          _ = ((n : ℝ) + 1) ^ 4 := by ring
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have habs : |((n : ℝ) + 1) ^ 3 * (hdiff (n + 1) * c (n + 1) ^ 3) -
          ((n : ℝ) + 1 / 2) ^ 3 * (hdiff n * c n ^ 3)| ≤ ((n : ℝ) + 1) ^ 4 := by
        rw [abs_le]; constructor <;> linarith only [ha1, ha2, hb1, hb2]
      linarith only [habs]) hza
    exact (h1.mul_right z).congr (fun n => by rw [pow_succ]; ring)
  have hsA_term : Summable (fun n : ℕ => 3 * ((((n : ℝ) + 1) ^ 2 * c (n + 1) ^ 3 -
      ((n : ℝ) + 1 / 2) ^ 2 * c n ^ 3) * z ^ (n + 1))) := by
    have h1 := summable_poly_bound (C := 3) (d := 2) (a := fun n =>
      3 * (((n : ℝ) + 1) ^ 2 * c (n + 1) ^ 3 - ((n : ℝ) + 1 / 2) ^ 2 * c n ^ 3)) (fun n => by
      have hb1 : ((n : ℝ) + 1) ^ 2 * c (n + 1) ^ 3 ≤ ((n : ℝ) + 1) ^ 2 :=
        mul_le_of_le_one_right (sq_nonneg _) (c_cube_le_one (n + 1))
      have hb2 : ((n : ℝ) + 1 / 2) ^ 2 * c n ^ 3 ≤ ((n : ℝ) + 1) ^ 2 :=
        (mul_le_of_le_one_right (sq_nonneg _) (c_cube_le_one n)).trans
          (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      have ha1 : 0 ≤ ((n : ℝ) + 1) ^ 2 * c (n + 1) ^ 3 := mul_nonneg (sq_nonneg _) (pow_nonneg (c_pos _).le 3)
      have ha2 : 0 ≤ ((n : ℝ) + 1 / 2) ^ 2 * c n ^ 3 := mul_nonneg (sq_nonneg _) (pow_nonneg (c_pos _).le 3)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have habs : |((n : ℝ) + 1) ^ 2 * c (n + 1) ^ 3 - ((n : ℝ) + 1 / 2) ^ 2 * c n ^ 3| ≤ ((n : ℝ) + 1) ^ 2 := by
        rw [abs_le]; constructor <;> linarith only [ha1, ha2, hb1, hb2]
      linarith only [habs]) hza
    exact (h1.mul_right z).congr (fun n => by rw [pow_succ]; ring)
  rw [← hsB_term.tsum_add hsA_term]
  convert tsum_zero with n
  have hrec := c_succ n
  have hh := hdiff_succ n
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hne1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hne2 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
  have hcub : ((n : ℝ) + 1) ^ 3 * c (n + 1) ^ 3 = ((n : ℝ) + 1 / 2) ^ 3 * c n ^ 3 := by
    have : (((n : ℝ) + 1) * c (n + 1)) ^ 3 = (((n : ℝ) + 1 / 2) * c n) ^ 3 := by rw [hrec]
    linarith
  have hsq : ((n : ℝ) + 1) ^ 2 * c (n + 1) ^ 3 = (((n : ℝ) + 1 / 2) ^ 3 / ((n : ℝ) + 1)) * c n ^ 3 := by
    field_simp [hne]; linarith
  have h1 : ((n : ℝ) + 1) ^ 3 * (hdiff (n + 1) * c (n + 1) ^ 3) -
      ((n : ℝ) + 1 / 2) ^ 3 * (hdiff n * c n ^ 3) =
      ((n : ℝ) + 1 / 2) ^ 3 * (1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 2)) * c n ^ 3 := by
    calc ((n : ℝ) + 1) ^ 3 * (hdiff (n + 1) * c (n + 1) ^ 3) -
          ((n : ℝ) + 1 / 2) ^ 3 * (hdiff n * c n ^ 3)
        = (((n : ℝ) + 1) ^ 3 * c (n + 1) ^ 3) * hdiff (n + 1) -
          ((n : ℝ) + 1 / 2) ^ 3 * c n ^ 3 * hdiff n := by ring
      _ = ((n : ℝ) + 1 / 2) ^ 3 * c n ^ 3 * (hdiff (n + 1) - hdiff n) := by rw [hcub]; ring
      _ = ((n : ℝ) + 1 / 2) ^ 3 * (1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 2)) * c n ^ 3 := by
          rw [hh]; ring
  rw [h1, hsq]
  have hzero : 6 * (((n : ℝ) + 1 / 2) ^ 3 * (1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 2))) +
      3 * (((n : ℝ) + 1 / 2) ^ 3 / ((n : ℝ) + 1) - ((n : ℝ) + 1 / 2) ^ 2) = 0 := by
    field_simp [hne, hne1, hne2]
    ring
  linear_combination (c n ^ 3 * z ^ (n + 1)) * hzero

/-! ### Part 3A: Asymptotic `ellK (1 - m) - (1/2) * log (16 / m) → 0` as `m → 0+` -/

lemma ellK_one_sub_eq_u_integral {m : ℝ} (hm0 : 0 < m) (_hm1 : m < 1) :
    ellK (1 - m) = ∫ u in (0 : ℝ)..1, 2 / Real.sqrt (4 * u ^ 2 + m * (1 - u ^ 2) ^ 2) := by
  unfold ellK
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ => 1 / Real.sqrt (1 - (1 - m) * Real.sin θ ^ 2)) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
  rw [sub_self, sub_zero] at hsub
  have hstep1 : (∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - (1 - m) * Real.sin θ ^ 2)) =
      ∫ φ in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (Real.sin φ ^ 2 + m * Real.cos φ ^ 2) := by
    rw [← hsub]
    refine intervalIntegral.integral_congr (fun φ _ => ?_)
    rw [Real.sin_pi_div_two_sub]
    have hcs : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    congr 2; linarith
  rw [hstep1, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  let ψ : ℝ → ℝ := fun u => 2 * Real.arctan u
  let ψ' : ℝ → ℝ := fun u => 2 / (1 + u ^ 2)
  have hψ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' u) (Ioo 0 1) u := by
    intro u _
    have h := (Real.hasDerivAt_arctan u).const_mul 2
    refine h.hasDerivWithinAt.congr_deriv ?_
    simp only [ψ']; ring
  have hψ_inj : InjOn ψ (Ioo 0 1) := by
    intro a _ b _ hab
    have : Real.arctan a = Real.arctan b := by linarith [show 2 * Real.arctan a = 2 * Real.arctan b from hab]
    exact Real.arctan_injective this
  have hψ_img : ψ '' Ioo 0 1 = Ioo 0 (Real.pi / 2) := by
    ext φ
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [ψ]
      have h1 : 0 < Real.arctan u := Real.arctan_pos.mpr hu.1
      have h2 : Real.arctan u < Real.pi / 4 := by
        rw [← Real.arctan_one]
        exact Real.arctan_strictMono hu.2
      exact ⟨by linarith, by linarith⟩
    · intro hφ
      have hpi := Real.pi_pos
      refine ⟨Real.tan (φ / 2), ⟨?_, ?_⟩, ?_⟩
      · rw [Real.tan_eq_sin_div_cos]
        exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2, hpi]))
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, hpi], by linarith [hφ.2, hpi]⟩)
      · rw [← Real.tan_pi_div_four]
        exact Real.strictMonoOn_tan ⟨by linarith [hφ.1, hpi], by linarith [hφ.2, hpi]⟩
          ⟨by linarith [hpi], by linarith [hpi]⟩ (by linarith [hφ.2])
      · simp only [ψ]
        rw [Real.arctan_tan (by linarith [hφ.1, hpi]) (by linarith [hφ.2, hpi])]
        ring
  rw [← hψ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj]
  refine setIntegral_congr_fun measurableSet_Ioo (fun u _ => ?_)
  have h1u : 0 < 1 + u ^ 2 := by positivity
  have hψ'pos : 0 < ψ' u := div_pos (by norm_num) h1u
  rw [smul_eq_mul, abs_of_pos hψ'pos]
  simp only [ψ, ψ']
  have hsin : Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt h1u.le
    have hsp : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr h1u
    field_simp [hsp.ne', h1u.ne']
    rw [hsq]
  have hcos : Real.cos (2 * Real.arctan u) = (1 - u ^ 2) / (1 + u ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_arctan]
    have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt h1u.le
    have hsp : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr h1u
    field_simp [hsp.ne', h1u.ne']
    rw [hsq]; ring
  rw [hsin, hcos]
  have hrad : (2 * u / (1 + u ^ 2)) ^ 2 + m * ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 =
      (4 * u ^ 2 + m * (1 - u ^ 2) ^ 2) / (1 + u ^ 2) ^ 2 := by
    field_simp [h1u.ne']; ring
  have hnum_pos : 0 < 4 * u ^ 2 + m * (1 - u ^ 2) ^ 2 := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp [hm0]
    · have : 0 < 4 * u ^ 2 := by positivity
      have : 0 ≤ m * (1 - u ^ 2) ^ 2 := by positivity
      linarith
  rw [hrad, Real.sqrt_div hnum_pos.le, Real.sqrt_sq h1u.le]
  have hsp : 0 < Real.sqrt (4 * u ^ 2 + m * (1 - u ^ 2) ^ 2) := Real.sqrt_pos.mpr hnum_pos
  field_simp [h1u.ne', hsp.ne']

lemma ellK_one_sub_sandwich {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    Real.log (2 + Real.sqrt (4 + m)) - Real.log (Real.sqrt m) ≤ ellK (1 - m) ∧
    ellK (1 - m) ≤ (Real.log (2 + Real.sqrt (4 + m)) - Real.log (Real.sqrt m)) +
      (m / 4) * (Real.log (4 + m) - Real.log m) := by
  rw [ellK_one_sub_eq_u_integral hm0 hm1]
  have hintL : ∫ u in (0 : ℝ)..1, 2 / Real.sqrt (4 * u ^ 2 + m) =
      Real.log (2 + Real.sqrt (4 + m)) - Real.log (Real.sqrt m) := by
    have hF : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x => Real.log (2 * x + Real.sqrt (4 * x ^ 2 + m)))
          (2 / Real.sqrt (4 * u ^ 2 + m)) u := by
      intro u _
      have hq : 0 < 4 * u ^ 2 + m := by positivity
      have hsq : Real.sqrt (4 * u ^ 2 + m) ^ 2 = 4 * u ^ 2 + m := Real.sq_sqrt hq.le
      have hsp : 0 < Real.sqrt (4 * u ^ 2 + m) := Real.sqrt_pos.mpr hq
      have harg : 0 < 2 * u + Real.sqrt (4 * u ^ 2 + m) := by
        have hgt : |2 * u| < Real.sqrt (4 * u ^ 2 + m) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
        linarith [(abs_lt.mp hgt).1]
      have h1 : HasDerivAt (fun x : ℝ => 4 * x ^ 2 + m) (8 * u) u := by
        have := ((hasDerivAt_pow 2 u).const_mul 4).add_const m
        refine this.congr_deriv ?_; ring
      have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (4 * x ^ 2 + m)) (8 * u / (2 * Real.sqrt (4 * u ^ 2 + m))) u :=
        h1.sqrt hq.ne'
      have h3 : HasDerivAt (fun x : ℝ => 2 * x + Real.sqrt (4 * x ^ 2 + m))
          (2 + 8 * u / (2 * Real.sqrt (4 * u ^ 2 + m))) u := by
        simpa using ((hasDerivAt_id u).const_mul 2).fun_add h2
      refine (h3.log harg.ne').congr_deriv ?_
      have : 2 + 8 * u / (2 * Real.sqrt (4 * u ^ 2 + m)) =
          2 * (2 * u + Real.sqrt (4 * u ^ 2 + m)) / Real.sqrt (4 * u ^ 2 + m) := by
        field_simp [hsp.ne']; ring
      rw [this, div_div, mul_comm (Real.sqrt (4 * u ^ 2 + m)), ← div_div,
          mul_div_cancel_right₀ _ harg.ne']
    have hcont : Continuous (fun u : ℝ => 2 / Real.sqrt (4 * u ^ 2 + m)) :=
      continuous_const.div (Continuous.sqrt (by fun_prop)) (fun u => (Real.sqrt_pos.mpr (by positivity)).ne')
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable (μ := volume) _ _)
    simpa [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_one, one_pow] using h
  have hintU : ∫ u in (0 : ℝ)..1, 2 * m * u / (4 * u ^ 2 + m) =
      (m / 4) * (Real.log (4 + m) - Real.log m) := by
    have hG : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x => (m / 4) * Real.log (4 * x ^ 2 + m))
          (2 * m * u / (4 * u ^ 2 + m)) u := by
      intro u _
      have hq : 0 < 4 * u ^ 2 + m := by positivity
      have h1 : HasDerivAt (fun x : ℝ => 4 * x ^ 2 + m) (8 * u) u := by
        have := ((hasDerivAt_pow 2 u).const_mul 4).add_const m
        refine this.congr_deriv ?_; ring
      refine ((h1.log hq.ne').const_mul (m / 4)).congr_deriv ?_
      field_simp [hq.ne']; ring
    have hcont : Continuous (fun u : ℝ => 2 * m * u / (4 * u ^ 2 + m)) :=
      (by fun_prop : Continuous (fun u : ℝ => 2 * m * u)).div (by fun_prop) (fun u => (by positivity : 0 < 4 * u ^ 2 + m).ne')
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable (μ := volume) _ _)
    simp only [one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add] at h
    linarith
  have hcontK : ContinuousOn (fun u : ℝ => 2 / Real.sqrt (4 * u ^ 2 + m * (1 - u ^ 2) ^ 2)) (Icc 0 1) := by
    refine continuousOn_const.div (ContinuousOn.sqrt (by fun_prop)) (fun u _ => ?_)
    have hpos : 0 < 4 * u ^ 2 + m * (1 - u ^ 2) ^ 2 := by
      rcases eq_or_ne u 0 with rfl | hu
      · simp [hm0]
      · have : 0 < 4 * u ^ 2 := by positivity
        have : 0 ≤ m * (1 - u ^ 2) ^ 2 := by positivity
        linarith
    exact (Real.sqrt_pos.mpr hpos).ne'
  have hcontL : Continuous (fun u : ℝ => 2 / Real.sqrt (4 * u ^ 2 + m)) :=
    continuous_const.div (Continuous.sqrt (by fun_prop)) (fun u => (Real.sqrt_pos.mpr (by positivity)).ne')
  have hcontU : Continuous (fun u : ℝ => 2 * m * u / (4 * u ^ 2 + m)) :=
    (by fun_prop : Continuous (fun u : ℝ => 2 * m * u)).div (by fun_prop) (fun u => (by positivity : 0 < 4 * u ^ 2 + m).ne')
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1,
      2 / Real.sqrt (4 * u ^ 2 + m) ≤ 2 / Real.sqrt (4 * u ^ 2 + m * (1 - u ^ 2) ^ 2) ∧
      2 / Real.sqrt (4 * u ^ 2 + m * (1 - u ^ 2) ^ 2) ≤
        2 / Real.sqrt (4 * u ^ 2 + m) + 2 * m * u / (4 * u ^ 2 + m) := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith
    have hsq_le : (1 - u ^ 2) ^ 2 ≤ 1 := by nlinarith
    have hA_pos : 0 < 4 * u ^ 2 + m * (1 - u ^ 2) ^ 2 := by
      rcases eq_or_lt_of_le hu0 with rfl | hup
      · simp [hm0]
      · have : 0 < 4 * u ^ 2 := by positivity
        have : 0 ≤ m * (1 - u ^ 2) ^ 2 := by positivity
        linarith
    have hB_pos : 0 < 4 * u ^ 2 + m := by positivity
    set sA := Real.sqrt (4 * u ^ 2 + m * (1 - u ^ 2) ^ 2)
    set sB := Real.sqrt (4 * u ^ 2 + m)
    have hsA : 0 < sA := Real.sqrt_pos.mpr hA_pos
    have hsB : 0 < sB := Real.sqrt_pos.mpr hB_pos
    have hsA2 : sA ^ 2 = 4 * u ^ 2 + m * (1 - u ^ 2) ^ 2 := Real.sq_sqrt hA_pos.le
    have hsB2 : sB ^ 2 = 4 * u ^ 2 + m := Real.sq_sqrt hB_pos.le
    have hsAB : sA ≤ sB := Real.sqrt_le_sqrt (by nlinarith)
    constructor
    · exact div_le_div_of_nonneg_left (by norm_num) hsA hsAB
    · rcases eq_or_lt_of_le hu0 with rfl | hup
      · simp [sA, sB]
      · have hsA_ge : 2 * u ≤ sA := by
          rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * u)]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 - u ^ 2)])
        have hdiff : 2 / sA - 2 / sB = 2 * m * u ^ 2 * (2 - u ^ 2) / (sA * sB * (sA + sB)) := by
          have hsum_pos : 0 < sA + sB := add_pos hsA hsB
          field_simp [hsA.ne', hsB.ne', hsum_pos.ne']
          nlinarith [hsA2, hsB2]
        have hle_diff : 2 / sA - 2 / sB ≤ 2 * m * u / (4 * u ^ 2 + m) := by
          rw [hdiff]
          have hnum : 2 * m * u ^ 2 * (2 - u ^ 2) ≤ 4 * m * u ^ 2 := by
            have hmu : 0 ≤ m * u ^ 2 := mul_nonneg hm0.le (sq_nonneg u)
            nlinarith [sq_nonneg u]
          have hden : 2 * u * (4 * u ^ 2 + m) ≤ sA * sB * (sA + sB) := by
            rw [← hsB2]
            have : sB ≤ sA + sB := by linarith
            nlinarith [mul_le_mul_of_nonneg_right hsA_ge (sq_nonneg sB)]
          have hden_pos : 0 < 2 * u * (4 * u ^ 2 + m) := by positivity
          calc 2 * m * u ^ 2 * (2 - u ^ 2) / (sA * sB * (sA + sB))
              ≤ (4 * m * u ^ 2) / (2 * u * (4 * u ^ 2 + m)) :=
                div_le_div₀ (by positivity) hnum hden_pos hden
            _ = 2 * m * u / (4 * u ^ 2 + m) := by field_simp [hup.ne', hB_pos.ne']; ring
        linarith
  have hiK := hcontK.intervalIntegrable_of_Icc zero_le_one (μ := volume)
  have hiL := hcontL.intervalIntegrable (μ := volume) 0 1
  have hiU := hcontU.intervalIntegrable (μ := volume) 0 1
  constructor
  · rw [← hintL]
    exact intervalIntegral.integral_mono_on zero_le_one hiL hiK (fun u hu => (hpt u hu).1)
  · rw [← hintL, ← hintU, ← intervalIntegral.integral_add hiL hiU]
    exact intervalIntegral.integral_mono_on zero_le_one hiK (hiL.add hiU) (fun u hu => (hpt u hu).2)

lemma tendsto_mul_log_zero : Tendsto (fun m : ℝ => m * Real.log m) (𝓝[>] 0) (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  simp only [pow_one, one_mul, add_zero] at h
  have hcomp := h.comp tendsto_inv_nhdsGT_zero
  have hneg : Tendsto (fun m : ℝ => -(Real.log m⁻¹ / m⁻¹)) (𝓝[>] 0) (𝓝 (-0)) := hcomp.neg
  simp only [neg_zero] at hneg
  refine hneg.congr' (eventually_nhdsWithin_of_forall fun m hm => ?_)
  rw [Real.log_inv, div_inv_eq_mul]
  ring

lemma ellK_one_sub_asymp :
    Tendsto (fun m : ℝ => ellK (1 - m) - (1 / 2 : ℝ) * Real.log (16 / m)) (𝓝[>] 0) (𝓝 0) := by
  have hL : Tendsto (fun m : ℝ => Real.log (2 + Real.sqrt (4 + m)) - Real.log (Real.sqrt m) -
      (1 / 2 : ℝ) * Real.log (16 / m)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Tendsto (fun m : ℝ => Real.log ((2 + Real.sqrt (4 + m)) / 4)) (𝓝[>] 0)
        (𝓝 (Real.log ((2 + Real.sqrt (4 + 0)) / 4))) := by
      refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
      have harg : (2 + Real.sqrt (4 + (0 : ℝ))) / 4 ≠ 0 := by
        have : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        simp [this]
      exact (ContinuousAt.log (by fun_prop) harg)
    have hval : Real.log ((2 + Real.sqrt (4 + (0 : ℝ))) / 4) = 0 := by
      have : Real.sqrt (4 + (0 : ℝ)) = 2 := by
        rw [add_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]; norm_num
    rw [hval] at hcont
    refine hcont.congr' (eventually_nhdsWithin_of_forall fun m hm => ?_)
    dsimp only
    have hm0 : 0 < m := hm
    have h4m : 0 < 4 + m := by linarith
    have hnum : 0 < 2 + Real.sqrt (4 + m) := by positivity
    rw [Real.log_div hnum.ne' (by norm_num), Real.log_sqrt hm0.le, Real.log_div (by norm_num) hm0.ne',
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have hU : Tendsto (fun m : ℝ => (m / 4) * (Real.log (4 + m) - Real.log m)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun m : ℝ => (m / 4) * Real.log (4 + m)) (𝓝[>] 0)
        (𝓝 (((0 : ℝ) / 4) * Real.log (4 + 0))) := by
      refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
      exact ((continuousAt_id.div_const 4).mul (ContinuousAt.log (by fun_prop) (by norm_num)))
    have h2 : Tendsto (fun m : ℝ => (1 / 4 : ℝ) * (m * Real.log m)) (𝓝[>] 0) (𝓝 ((1 / 4 : ℝ) * 0)) :=
      tendsto_mul_log_zero.const_mul (1 / 4 : ℝ)
    simp only [zero_div, zero_mul, mul_zero] at h1 h2
    have h3 := h1.sub h2
    simp only [sub_self] at h3
    refine h3.congr (fun m => by ring)
  have hR : Tendsto (fun m : ℝ => (Real.log (2 + Real.sqrt (4 + m)) - Real.log (Real.sqrt m) -
      (1 / 2 : ℝ) * Real.log (16 / m)) + (m / 4) * (Real.log (4 + m) - Real.log m)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hL.add hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hR ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with m hm
    linarith [(ellK_one_sub_sandwich hm.1 hm.2).1]
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with m hm
    linarith [(ellK_one_sub_sandwich hm.1 hm.2).2]

/-! ### Part 3B: Factored 3rd-order ODE uniqueness via `is_const_of_deriv_eq_zero` -/

lemma L3_sol_eq_quad
    {y1 y1' y1'' y2 y2' f f1 f2 f3 : ℝ → ℝ} {W0 : ℝ} (hW0 : W0 ≠ 0)
    (hy1_pos : ∀ m ∈ Ioo (0 : ℝ) (1 / 2), 0 < y1 m)
    (hy1_d : ∀ m ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt y1 (y1' m) m)
    (hy1'_d : ∀ m ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt y1' (y1'' m) m)
    (hy1_ode : ∀ m ∈ Ioo (0 : ℝ) (1 / 2),
      m * (1 - m) * y1'' m + (1 - 2 * m) * y1' m - (1 / 4 : ℝ) * y1 m = 0)
    (hy2_d : ∀ m ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt y2 (y2' m) m)
    (hW : ∀ m ∈ Ioo (0 : ℝ) (1 / 2),
      m * (1 - m) * (y1 m * y2' m - y1' m * y2 m) = W0)
    (hf_d : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f1 z) z)
    (hf1_d : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f1 (f2 z) z)
    (hf2_d : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f2 (f3 z) z)
    (hf_ode : ∀ z ∈ Ioo (0 : ℝ) 1, L3 z (f z) (f1 z) (f2 z) (f3 z) = 0) :
    ∃ c0 c1 c2 : ℝ, ∀ m ∈ Ioo (0 : ℝ) (1 / 2),
      f (4 * m * (1 - m)) = c0 * y1 m ^ 2 + c1 * (y1 m * y2 m) + c2 * y2 m ^ 2 := by
  let zf : ℝ → ℝ := fun m => 4 * m * (1 - m)
  let g0 : ℝ → ℝ := fun m => f (zf m)
  let g1 : ℝ → ℝ := fun m => f1 (zf m) * (4 * (1 - 2 * m))
  let g2 : ℝ → ℝ := fun m => f2 (zf m) * (4 * (1 - 2 * m)) ^ 2 - 8 * f1 (zf m)
  let g3 : ℝ → ℝ := fun m => f3 (zf m) * (4 * (1 - 2 * m)) ^ 3 - 24 * f2 (zf m) * (4 * (1 - 2 * m))
  have hz_mem : ∀ m ∈ Ioo (0 : ℝ) (1 / 2), zf m ∈ Ioo (0 : ℝ) 1 := fun m hm => by
    simp only [zf, mem_Ioo]
    exact ⟨by nlinarith [hm.1, hm.2], by nlinarith [sq_nonneg (2 * m - 1), hm.1, hm.2]⟩
  have hzf_d : ∀ m : ℝ, HasDerivAt zf (4 * (1 - 2 * m)) m := fun m => by
    have h1 : HasDerivAt (fun x : ℝ => 4 * x - 4 * x ^ 2) (4 - 4 * (2 * m)) m := by
      simpa using ((hasDerivAt_id m).const_mul 4).fun_sub ((hasDerivAt_pow 2 m).const_mul 4)
    have heq : zf = fun x : ℝ => 4 * x - 4 * x ^ 2 := by ext x; simp only [zf]; ring
    rw [heq]; refine h1.congr_deriv ?_; ring
  have hzp_d : ∀ m : ℝ, HasDerivAt (fun x : ℝ => 4 * (1 - 2 * x)) (-8) m := fun m => by
    have h1 : HasDerivAt (fun x : ℝ => 4 - 8 * x) (-8) m := by
      simpa using ((hasDerivAt_id m).const_mul 8).const_sub (4 : ℝ)
    have heq : (fun x : ℝ => 4 * (1 - 2 * x)) = (fun x : ℝ => 4 - 8 * x) := by ext x; ring
    rw [heq]; exact h1
  have hg0_d : ∀ m ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt g0 (g1 m) m := fun m hm => by
    simpa [Function.comp_def, g0, g1] using (hf_d (zf m) (hz_mem m hm)).comp m (hzf_d m)
  have hg1_d : ∀ m ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt g1 (g2 m) m := fun m hm => by
    have h1 : HasDerivAt (fun x => f1 (zf x)) (f2 (zf m) * (4 * (1 - 2 * m))) m := by
      simpa [Function.comp_def] using (hf1_d (zf m) (hz_mem m hm)).comp m (hzf_d m)
    refine (h1.fun_mul (hzp_d m)).congr_deriv ?_
    simp only [g2]; ring
  have hg2_d : ∀ m ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt g2 (g3 m) m := fun m hm => by
    have h1 : HasDerivAt (fun x => f2 (zf x)) (f3 (zf m) * (4 * (1 - 2 * m))) m := by
      simpa [Function.comp_def] using (hf2_d (zf m) (hz_mem m hm)).comp m (hzf_d m)
    have h2 : HasDerivAt (fun x => (4 * (1 - 2 * x)) ^ 2) (2 * (4 * (1 - 2 * m)) * (-8)) m := by
      simpa using (hzp_d m).fun_pow 2
    have h3 : HasDerivAt (fun x => f1 (zf x)) (f2 (zf m) * (4 * (1 - 2 * m))) m := by
      simpa [Function.comp_def] using (hf1_d (zf m) (hz_mem m hm)).comp m (hzf_d m)
    refine ((h1.fun_mul h2).fun_sub (h3.const_mul 8)).congr_deriv ?_
    simp only [g3]; ring
  let af : ℝ → ℝ := fun m => m * (1 - m)
  let ap : ℝ → ℝ := fun m => 1 - 2 * m
  have haf_d : ∀ m : ℝ, HasDerivAt af (ap m) m := fun m => by
    have h1 : HasDerivAt (fun x : ℝ => x - x ^ 2) (1 - 2 * m) m := by
      simpa using (hasDerivAt_id m).fun_sub (hasDerivAt_pow 2 m)
    have heq : af = fun x : ℝ => x - x ^ 2 := by ext x; simp only [af]; ring
    rw [heq]; exact h1
  have hap_d : ∀ m : ℝ, HasDerivAt ap (-2) m := fun m => by
    simpa using ((hasDerivAt_id m).const_mul 2).const_sub (1 : ℝ)
  let q : ℝ → ℝ := fun m => g0 m / y1 m ^ 2
  let r1 : ℝ → ℝ := fun m => af m * (g1 m - 2 * g0 m * (y1' m / y1 m))
  let r2 : ℝ → ℝ := fun m =>
    af m ^ 2 * y1 m ^ 2 * g2 m + af m * ap m * y1 m ^ 2 * g1 m -
    (1 / 2 : ℝ) * af m * y1 m ^ 2 * g0 m -
    2 * af m ^ 2 * y1 m * y1' m * g1 m + 2 * af m ^ 2 * y1' m ^ 2 * g0 m
  have hr2_d : ∀ m ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt r2 0 m := by
    intro m hm
    have h1 := haf_d m; have h2 := hap_d m
    have h3 := hy1_d m hm; have h4 := hy1'_d m hm
    have h5 := hg0_d m hm; have h6 := hg1_d m hm; have h7 := hg2_d m hm
    have hdT1 := (((h1.fun_pow 2).fun_mul (h3.fun_pow 2)).fun_mul h7)
    have hdT2 := (((h1.fun_mul h2).fun_mul (h3.fun_pow 2)).fun_mul h6)
    have hdT3 := (((h1.const_mul (1 / 2 : ℝ)).fun_mul (h3.fun_pow 2)).fun_mul h5)
    have hdT4 := (((((h1.fun_pow 2).const_mul 2).fun_mul h3).fun_mul h4).fun_mul h6)
    have hdT5 := ((((h1.fun_pow 2).const_mul 2).fun_mul (h4.fun_pow 2)).fun_mul h5)
    have hd := (((hdT1.fun_add hdT2).fun_sub hdT3).fun_sub hdT4).fun_add hdT5
    refine hd.congr_deriv ?_
    have hode_y := hy1_ode m hm
    have hode_f := hf_ode (zf m) (hz_mem m hm)
    have ha_pos : 0 < af m := mul_pos hm.1 (by linarith [hm.2])
    simp only [L3, af, ap, zf, g0, g1, g2, g3, Nat.cast_ofNat] at hode_f ⊢
    apply mul_left_cancel₀ ha_pos.ne'
    rw [mul_zero]
    linear_combination
      (4 * (m * (1 - m)) ^ 2 * y1' m * f (4 * m * (1 - m)) -
       2 * (m * (1 - m)) ^ 2 * y1 m * (f1 (4 * m * (1 - m)) * (4 * (1 - 2 * m)))) * hode_y +
      ((1 - 2 * m) * y1 m ^ 2) * hode_f
  have is_const_half : ∀ {h : ℝ → ℝ}, (∀ x ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt h 0 x) →
      ∀ m ∈ Ioo (0 : ℝ) (1 / 2), h m = h (1 / 4) := fun hd m hm =>
    (convex_Ioo (0 : ℝ) (1 / 2)).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hx, (hd x hx).hasFDerivAt.fderiv]
        ext; simp) hm ⟨by norm_num, by norm_num⟩
  have hr2_const : ∀ m ∈ Ioo (0 : ℝ) (1 / 2), r2 m = r2 (1 / 4) := is_const_half hr2_d
  let C2 : ℝ := r2 (1 / 4)
  let tf : ℝ → ℝ := fun m => y2 m / y1 m
  have htf_d : ∀ m ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt tf (W0 / (af m * y1 m ^ 2)) m := by
    intro m hm
    have hy1p := hy1_pos m hm
    have h1m : 1 - m ≠ 0 := by linarith [hm.2]
    have hd := (hy2_d m hm).fun_div (hy1_d m hm) hy1p.ne'
    refine hd.congr_deriv ?_
    have hWm := hW m hm
    simp only [af]
    rw [← hWm]
    field_simp [hy1p.ne', hm.1.ne', h1m]
  have hr1_d : ∀ m ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt r1 (r2 m / (af m * y1 m ^ 2)) m := by
    intro m hm
    have hy1p := hy1_pos m hm
    have h1m : 1 - m ≠ 0 := by linarith [hm.2]
    have hv_d := (hy1'_d m hm).fun_div (hy1_d m hm) hy1p.ne'
    have hprod := ((hg0_d m hm).const_mul 2).fun_mul hv_d
    have hinner := (hg1_d m hm).fun_sub hprod
    have hd := (haf_d m).fun_mul hinner
    refine hd.congr_deriv ?_
    have hode_y := hy1_ode m hm
    have hden : m * (1 - m) * y1 m ^ 2 ≠ 0 := by positivity [hm.1, show 0 < 1 - m by linarith [hm.2]]
    simp only [r2, af, ap]
    apply mul_left_cancel₀ hden
    have h1 : (m * (1 - m) * y1 m ^ 2) *
        ((1 - 2 * m) * (g1 m - 2 * g0 m * (y1' m / y1 m)) +
          m * (1 - m) * (g2 m - (2 * g1 m * (y1' m / y1 m) +
            2 * g0 m * ((y1'' m * y1 m - y1' m * y1' m) / y1 m ^ 2)))) =
        m * (1 - m) * (1 - 2 * m) * y1 m ^ 2 * g1 m -
        2 * m * (1 - m) * (1 - 2 * m) * y1 m * y1' m * g0 m +
        (m * (1 - m)) ^ 2 * y1 m ^ 2 * g2 m -
        2 * (m * (1 - m)) ^ 2 * y1 m * y1' m * g1 m -
        2 * (m * (1 - m)) ^ 2 * y1 m * y1'' m * g0 m +
        2 * (m * (1 - m)) ^ 2 * y1' m ^ 2 * g0 m := by
      field_simp [hy1p.ne']; ring
    rw [h1, mul_div_cancel₀ _ hden]
    linear_combination (-2 * m * (1 - m) * y1 m * g0 m) * hode_y
  have hr1_sub_d : ∀ m ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun x => r1 x - (C2 / W0) * tf x) 0 m := by
    intro m hm
    have hd := (hr1_d m hm).fun_sub ((htf_d m hm).const_mul (C2 / W0))
    refine hd.congr_deriv ?_
    rw [hr2_const m hm]
    have hy1p := hy1_pos m hm
    have h1m : 1 - m ≠ 0 := by linarith [hm.2]
    simp only [af]
    field_simp [hW0, hm.1.ne', h1m, hy1p.ne']
    ring
  have hr1_const : ∀ m ∈ Ioo (0 : ℝ) (1 / 2),
      r1 m - (C2 / W0) * tf m = r1 (1 / 4) - (C2 / W0) * tf (1 / 4) := is_const_half hr1_sub_d
  let C1 : ℝ := r1 (1 / 4) - (C2 / W0) * tf (1 / 4)
  have hq_d : ∀ m ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt q (r1 m / (af m * y1 m ^ 2)) m := by
    intro m hm
    have hy1p := hy1_pos m hm
    have h1m : 1 - m ≠ 0 := by linarith [hm.2]
    have hd := (hg0_d m hm).fun_div ((hy1_d m hm).fun_pow 2) (pow_ne_zero 2 hy1p.ne')
    refine hd.congr_deriv ?_
    simp only [r1, af, Nat.cast_ofNat]
    field_simp [hy1p.ne', hm.1.ne', h1m]
    ring
  have hq_sub_d : ∀ m ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun x => q x - (C1 / W0) * tf x - (C2 / (2 * W0 ^ 2)) * tf x ^ 2) 0 m := by
    intro m hm
    have hd1 := (htf_d m hm).const_mul (C1 / W0)
    have hd2 := ((htf_d m hm).fun_pow 2).const_mul (C2 / (2 * W0 ^ 2))
    have hd := ((hq_d m hm).fun_sub hd1).fun_sub hd2
    refine hd.congr_deriv ?_
    have hr1m : r1 m = (C2 / W0) * tf m + C1 := by linarith [hr1_const m hm]
    rw [hr1m]
    have hy1p := hy1_pos m hm
    have h1m : 1 - m ≠ 0 := by linarith [hm.2]
    simp only [af, Nat.cast_ofNat]
    field_simp [hW0, hm.1.ne', h1m, hy1p.ne']
    ring
  have hq_const : ∀ m ∈ Ioo (0 : ℝ) (1 / 2),
      q m - (C1 / W0) * tf m - (C2 / (2 * W0 ^ 2)) * tf m ^ 2 =
      q (1 / 4) - (C1 / W0) * tf (1 / 4) - (C2 / (2 * W0 ^ 2)) * tf (1 / 4) ^ 2 := is_const_half hq_sub_d
  let C0 : ℝ := q (1 / 4) - (C1 / W0) * tf (1 / 4) - (C2 / (2 * W0 ^ 2)) * tf (1 / 4) ^ 2
  refine ⟨C0, C1 / W0, C2 / (2 * W0 ^ 2), fun m hm => ?_⟩
  have hy1p := hy1_pos m hm
  have hqm : q m = C0 + (C1 / W0) * tf m + (C2 / (2 * W0 ^ 2)) * tf m ^ 2 := by
    linarith [hq_const m hm]
  simp only [q, tf, g0, zf] at hqm
  field_simp [hy1p.ne'] at hqm ⊢
  linarith

/-! ### Part 3C: Uniqueness of quadratic coefficients from `y1 → 1`, `y2 → +∞` -/

lemma quad_coeffs_zero_of_tendsto_zero
    {y1 y2 : ℝ → ℝ} {c0 c1 c2 : ℝ}
    (hy1 : Tendsto y1 (𝓝[>] 0) (𝓝 1))
    (hy2 : Tendsto y2 (𝓝[>] 0) atTop)
    (hlim : Tendsto (fun m => c0 * y1 m ^ 2 + c1 * (y1 m * y2 m) + c2 * y2 m ^ 2) (𝓝[>] 0) (𝓝 0)) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have hy2_inv : Tendsto (fun m => (y2 m)⁻¹) (𝓝[>] 0) (𝓝 0) := tendsto_inv_atTop_zero.comp hy2
  have hc2 : c2 = 0 := by
    have hdiv : Tendsto (fun m => (c0 * y1 m ^ 2 + c1 * (y1 m * y2 m) + c2 * y2 m ^ 2) * (y2 m)⁻¹ ^ 2)
        (𝓝[>] 0) (𝓝 (0 * 0 ^ 2)) := hlim.mul (hy2_inv.pow 2)
    have hdiv2 : Tendsto (fun m => c0 * (y1 m ^ 2 * (y2 m)⁻¹ ^ 2) + c1 * (y1 m * (y2 m)⁻¹) + c2)
        (𝓝[>] 0) (𝓝 (c0 * (1 ^ 2 * 0 ^ 2) + c1 * (1 * 0) + c2)) :=
      (((hy1.pow 2).mul (hy2_inv.pow 2)).const_mul c0).add
        ((hy1.mul hy2_inv).const_mul c1) |>.add tendsto_const_nhds
    have hcongr : ∀ᶠ m in 𝓝[>] 0,
        (c0 * y1 m ^ 2 + c1 * (y1 m * y2 m) + c2 * y2 m ^ 2) * (y2 m)⁻¹ ^ 2 =
        c0 * (y1 m ^ 2 * (y2 m)⁻¹ ^ 2) + c1 * (y1 m * (y2 m)⁻¹) + c2 := by
      filter_upwards [hy2.eventually (eventually_gt_atTop (0 : ℝ))] with m hm
      field_simp [hm.ne']
    have heq := tendsto_nhds_unique (hdiv.congr' hcongr) hdiv2
    simpa using heq.symm
  subst hc2
  simp only [zero_mul, add_zero] at hlim
  have hc1 : c1 = 0 := by
    have hdiv : Tendsto (fun m => (c0 * y1 m ^ 2 + c1 * (y1 m * y2 m)) * (y2 m)⁻¹)
        (𝓝[>] 0) (𝓝 (0 * 0)) := hlim.mul hy2_inv
    have hdiv2 : Tendsto (fun m => c0 * (y1 m ^ 2 * (y2 m)⁻¹) + c1 * y1 m)
        (𝓝[>] 0) (𝓝 (c0 * (1 ^ 2 * 0) + c1 * 1)) :=
      (((hy1.pow 2).mul hy2_inv).const_mul c0).add (hy1.const_mul c1)
    have hcongr : ∀ᶠ m in 𝓝[>] 0,
        (c0 * y1 m ^ 2 + c1 * (y1 m * y2 m)) * (y2 m)⁻¹ =
        c0 * (y1 m ^ 2 * (y2 m)⁻¹) + c1 * y1 m := by
      filter_upwards [hy2.eventually (eventually_gt_atTop (0 : ℝ))] with m hm
      field_simp [hm.ne']
    have heq := tendsto_nhds_unique (hdiv.congr' hcongr) hdiv2
    simpa using heq.symm
  subst hc1
  simp only [zero_mul, add_zero] at hlim
  have hc0 : c0 = 0 := by
    have hlim2 : Tendsto (fun m => c0 * y1 m ^ 2) (𝓝[>] 0) (𝓝 (c0 * 1 ^ 2)) :=
      (hy1.pow 2).const_mul c0
    have heq := tendsto_nhds_unique hlim hlim2
    simpa using heq.symm
  exact ⟨hc0, rfl, rfl⟩

/-! ### Part 4: Final Assembly for `mo-507693` -/

lemma Y_pos_on_Ioo {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) : 0 < Y m := by
  have hs : Summable (fun n : ℕ => c n ^ 2 * m ^ n) :=
    summable_poly_bound (C := 1) (d := 0) (fun n => by
      rw [abs_of_nonneg (sq_nonneg _)]; simpa using c_sq_le_one n)
      (by rw [abs_of_nonneg hm0]; exact hm1)
  have hge : c 0 ^ 2 * m ^ 0 ≤ Y m :=
    hs.le_tsum 0 (fun n _ => mul_nonneg (sq_nonneg _) (pow_nonneg hm0 n))
  simp only [c_zero, one_pow, pow_zero, mul_one] at hge
  linarith

lemma Y1_pos_at_half : 0 < Y1 (1 / 2) := by
  have hs : Summable (fun n : ℕ => c (n + 1) ^ 2 * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) :=
    summable_poly_bound (C := 1) (d := 1) (fun n => by
      rw [abs_of_nonneg (by positivity [c_pos (n + 1)])]
      have hsq := c_sq_le_one (n + 1); nlinarith) (by norm_num)
  have hge : c (0 + 1) ^ 2 * (((0 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ 0 ≤ Y1 (1 / 2) :=
    hs.le_tsum 0 (fun n _ => by positivity [c_pos (n + 1)])
  norm_num at hge
  have hc1 : 0 < c 1 := c_pos 1
  nlinarith

lemma Y_zero : Y 0 = 1 := by
  unfold Y
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp [c_zero]

lemma A_zero : A 0 = 1 := by
  unfold A
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp [c_zero]

lemma B_zero : B 0 = 0 := by
  unfold B
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp [hdiff_zero]

lemma wronskian_Y_const :
    ∃ W0 : ℝ, W0 ≠ 0 ∧ ∀ m ∈ Ioo (0 : ℝ) 1,
      m * (1 - m) * (Y m * (-Y1 (1 - m)) - Y1 m * Y (1 - m)) = W0 := by
  let W : ℝ → ℝ := fun m => m * (1 - m) * (Y m * (-Y1 (1 - m)) - Y1 m * Y (1 - m))
  have hW_d : ∀ m ∈ Ioo (0 : ℝ) 1, HasDerivAt W 0 m := by
    intro m hm
    have hm_abs : |m| < 1 := abs_lt.mpr ⟨by linarith [hm.1], hm.2⟩
    have h1m_abs : |1 - m| < 1 := abs_lt.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) m := by
      simpa using (hasDerivAt_id m).const_sub (1 : ℝ)
    have hY := hasDerivAt_Y hm_abs
    have hY1 := hasDerivAt_Y1 hm_abs
    have hY2_d : HasDerivAt (fun x => Y (1 - x)) (-Y1 (1 - m)) m := by
      have h := (hasDerivAt_Y h1m_abs).comp m hsub
      simpa [Function.comp_def] using h
    have hY2'_d : HasDerivAt (fun x => -Y1 (1 - x)) (Y2 (1 - m)) m := by
      have h := ((hasDerivAt_Y1 h1m_abs).comp m hsub).fun_neg
      simpa [Function.comp_def] using h
    have haf : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * m) m := by
      have h1 : HasDerivAt (fun x : ℝ => x - x ^ 2) (1 - 2 * m) m := by
        simpa using (hasDerivAt_id m).fun_sub (hasDerivAt_pow 2 m)
      have heq : (fun x : ℝ => x * (1 - x)) = (fun x : ℝ => x - x ^ 2) := by ext x; ring
      rw [heq]; exact h1
    have hd := haf.fun_mul ((hY.fun_mul hY2'_d).fun_sub (hY1.fun_mul hY2_d))
    refine hd.congr_deriv ?_
    have hode1 := Y_ode hm_abs
    have hode2 := Y_ode h1m_abs
    linear_combination Y m * hode2 - Y (1 - m) * hode1
  have hconst : ∀ m ∈ Ioo (0 : ℝ) 1, W m = W (1 / 2) := fun m hm =>
    (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hW_d x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hx, (hW_d x hx).hasFDerivAt.fderiv]
        ext; simp) hm ⟨by norm_num, by norm_num⟩
  refine ⟨W (1 / 2), ?_, hconst⟩
  have h1 : 0 < Y (1 / 2) := Y_pos_on_Ioo (by norm_num) (by norm_num)
  have h2 : 0 < Y1 (1 / 2) := Y1_pos_at_half
  have hval : W (1 / 2) = -(1 / 2 : ℝ) * Y (1 / 2) * Y1 (1 / 2) := by
    simp only [W]; norm_num; ring
  rw [hval]
  nlinarith

lemma Y_one_sub_tendsto_atTop :
    Tendsto (fun m : ℝ => Y (1 - m)) (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun m : ℝ => (1 / Real.pi) * Real.log (16 / m)) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun m : ℝ => 16 * m⁻¹) (𝓝[>] 0) atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 16) tendsto_inv_nhdsGT_zero
    have h2 : Tendsto (fun m : ℝ => Real.log (16 / m)) (𝓝[>] 0) atTop := by
      have := Real.tendsto_log_atTop.comp h1
      refine this.congr (fun m => by simp [div_eq_mul_inv])
    exact Filter.Tendsto.const_mul_atTop (div_pos one_pos Real.pi_pos) h2
  have hdiff_lim : Tendsto (fun m : ℝ => (2 / Real.pi) * (ellK (1 - m) - (1 / 2 : ℝ) * Real.log (16 / m)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ellK_one_sub_asymp.const_mul (2 / Real.pi)
  have hsum : Tendsto (fun m : ℝ => (2 / Real.pi) * (ellK (1 - m) - (1 / 2 : ℝ) * Real.log (16 / m)) +
      (1 / Real.pi) * Real.log (16 / m)) (𝓝[>] 0) atTop :=
    Filter.Tendsto.add_atTop hdiff_lim hlog
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with m hm
  have heq := ellK_eq_half_pi_mul_Y (m := 1 - m) (by linarith [hm.2]) (by linarith [hm.1])
  change ellK (1 - m) = (Real.pi / 2) * Y (1 - m) at heq
  rw [heq]
  have hpi := Real.pi_pos.ne'
  field_simp [hpi]
  ring

lemma clausen_identity :
    ∀ m ∈ Ioo (0 : ℝ) (1 / 2), A (4 * m * (1 - m)) = Y m ^ 2 := by
  obtain ⟨W0, hW0, hW⟩ := wronskian_Y_const
  have hsub_d : ∀ m ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun x => Y (1 - x)) (-Y1 (1 - m)) m := by
    intro m hm
    have h1m : |1 - m| < 1 := abs_lt.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩
    have hs : HasDerivAt (fun x : ℝ => 1 - x) (-1) m := by simpa using (hasDerivAt_id m).const_sub (1 : ℝ)
    simpa [Function.comp_def] using (hasDerivAt_Y h1m).comp m hs
  obtain ⟨a0, a1, a2, hquad⟩ := L3_sol_eq_quad hW0
    (y1 := Y) (y1' := Y1) (y1'' := Y2) (y2 := fun x => Y (1 - x)) (y2' := fun x => -Y1 (1 - x))
    (f := A) (f1 := A1) (f2 := A2) (f3 := A3)
    (fun m hm => Y_pos_on_Ioo hm.1.le (by linarith [hm.2]))
    (fun m hm => hasDerivAt_Y (abs_lt.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩))
    (fun m hm => hasDerivAt_Y1 (abs_lt.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩))
    (fun m hm => Y_ode (abs_lt.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩))
    hsub_d
    (fun m hm => hW m ⟨hm.1, by linarith [hm.2]⟩)
    (fun z hz => hasDerivAt_A (abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩))
    (fun z hz => hasDerivAt_A1 (abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩))
    (fun z hz => hasDerivAt_A2 (abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩))
    (fun z hz => L3_A (abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩))
  have hY0 : Tendsto Y (𝓝[>] 0) (𝓝 1) := by
    rw [← Y_zero]
    exact (hasDerivAt_Y (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hA0 : Tendsto (fun m : ℝ => A (4 * m * (1 - m))) (𝓝[>] 0) (𝓝 1) := by
    have hcontA : ContinuousAt A 0 := (hasDerivAt_A (by norm_num)).continuousAt
    have hz0 : Tendsto (fun m : ℝ => 4 * m * (1 - m)) (𝓝[>] 0) (𝓝 0) := by
      have h := (show Continuous (fun m : ℝ => 4 * m * (1 - m)) by fun_prop).continuousAt (x := (0 : ℝ))
      simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h := hcontA.tendsto.comp hz0
    simpa [A_zero, Function.comp_def] using h
  have hlim : Tendsto (fun m : ℝ => (a0 - 1) * Y m ^ 2 + a1 * (Y m * Y (1 - m)) + a2 * Y (1 - m) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have hsub : Tendsto (fun m : ℝ => A (4 * m * (1 - m)) - Y m ^ 2) (𝓝[>] 0) (𝓝 (1 - 1 ^ 2)) :=
      hA0.sub (hY0.pow 2)
    simp only [one_pow, sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with m hm
    rw [hquad m hm]; ring
  obtain ⟨ha0, ha1, ha2⟩ := quad_coeffs_zero_of_tendsto_zero hY0 Y_one_sub_tendsto_atTop hlim
  intro m hm
  rw [hquad m hm, ha1, ha2, show a0 = 1 by linarith]
  ring

lemma guillera_rogers_identity :
    ∀ m ∈ Ioo (0 : ℝ) (1 / 2),
      A (4 * m * (1 - m)) * Real.log (4 * m * (1 - m)) + 6 * B (4 * m * (1 - m)) =
        Real.log 64 * Y m ^ 2 - Real.pi * (Y m * Y (1 - m)) := by
  obtain ⟨W0, hW0, hW⟩ := wronskian_Y_const
  have hsub_d : ∀ m ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun x => Y (1 - x)) (-Y1 (1 - m)) m := by
    intro m hm
    have h1m : |1 - m| < 1 := abs_lt.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩
    have hs : HasDerivAt (fun x : ℝ => 1 - x) (-1) m := by simpa using (hasDerivAt_id m).const_sub (1 : ℝ)
    simpa [Function.comp_def] using (hasDerivAt_Y h1m).comp m hs
  let F0 : ℝ → ℝ := fun z => A z * Real.log z + 6 * B z
  let F1 : ℝ → ℝ := fun z => A1 z * Real.log z + A z / z + 6 * B1 z
  let F2 : ℝ → ℝ := fun z => A2 z * Real.log z + 2 * A1 z / z - A z / z ^ 2 + 6 * B2 z
  let F3 : ℝ → ℝ := fun z => A3 z * Real.log z + 3 * A2 z / z - 3 * A1 z / z ^ 2 + 2 * A z / z ^ 3 + 6 * B3 z
  have hF0_d : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt F0 (F1 z) z := by
    intro z hz
    have hza : |z| < 1 := abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩
    have hd := ((hasDerivAt_A hza).fun_mul (Real.hasDerivAt_log hz.1.ne')).fun_add
      ((hasDerivAt_B hza).const_mul 6)
    refine hd.congr_deriv ?_; simp only [F1]; field_simp [hz.1.ne']
  have hF1_d : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt F1 (F2 z) z := by
    intro z hz
    have hza : |z| < 1 := abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩
    have hd1 := (hasDerivAt_A1 hza).fun_mul (Real.hasDerivAt_log hz.1.ne')
    have hd2 := (hasDerivAt_A hza).fun_div (hasDerivAt_id z) hz.1.ne'
    have hd3 := (hasDerivAt_B1 hza).const_mul 6
    refine ((hd1.fun_add hd2).fun_add hd3).congr_deriv ?_
    simp only [F2, id_eq]; field_simp [hz.1.ne']; ring
  have hF2_d : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt F2 (F3 z) z := by
    intro z hz
    have hza : |z| < 1 := abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩
    have hd1 := (hasDerivAt_A2 hza).fun_mul (Real.hasDerivAt_log hz.1.ne')
    have hd2 := ((hasDerivAt_A1 hza).const_mul 2).fun_div (hasDerivAt_id z) hz.1.ne'
    have hd3 := (hasDerivAt_A hza).fun_div (hasDerivAt_pow 2 z) (pow_ne_zero 2 hz.1.ne')
    have hd4 := (hasDerivAt_B2 hza).const_mul 6
    refine (((hd1.fun_add hd2).fun_sub hd3).fun_add hd4).congr_deriv ?_
    simp only [F3, id_eq, Nat.cast_ofNat]; field_simp [hz.1.ne']; ring
  obtain ⟨b0, b1, b2, hquad⟩ := L3_sol_eq_quad hW0
    (y1 := Y) (y1' := Y1) (y1'' := Y2) (y2 := fun x => Y (1 - x)) (y2' := fun x => -Y1 (1 - x))
    (f := F0) (f1 := F1) (f2 := F2) (f3 := F3)
    (fun m hm => Y_pos_on_Ioo hm.1.le (by linarith [hm.2]))
    (fun m hm => hasDerivAt_Y (abs_lt.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩))
    (fun m hm => hasDerivAt_Y1 (abs_lt.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩))
    (fun m hm => Y_ode (abs_lt.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩))
    hsub_d
    (fun m hm => hW m ⟨hm.1, by linarith [hm.2]⟩)
    hF0_d hF1_d hF2_d
    (fun z hz => L3_A_log_add_six_B hz.1 hz.2)
  have hY0 : Tendsto Y (𝓝[>] 0) (𝓝 1) := by
    rw [← Y_zero]
    exact (hasDerivAt_Y (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hB0 : Tendsto (fun m : ℝ => 6 * B (4 * m * (1 - m))) (𝓝[>] 0) (𝓝 0) := by
    have hcontB : ContinuousAt B 0 := (hasDerivAt_B (by norm_num)).continuousAt
    have hz0 : Tendsto (fun m : ℝ => 4 * m * (1 - m)) (𝓝[>] 0) (𝓝 0) := by
      have h := (show Continuous (fun m : ℝ => 4 * m * (1 - m)) by fun_prop).continuousAt (x := (0 : ℝ))
      simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h := (hcontB.tendsto.comp hz0).const_mul 6
    simpa [B_zero] using h
  have hT2 : Tendsto (fun m : ℝ => Y m ^ 2 * Real.log (1 - m)) (𝓝[>] 0) (𝓝 0) := by
    have hlog1 : Tendsto (fun m : ℝ => Real.log (1 - m)) (𝓝[>] 0) (𝓝 (Real.log (1 - 0))) :=
      (ContinuousAt.log (by fun_prop) (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using (hY0.pow 2).mul hlog1
  have hT3 : Tendsto (fun m : ℝ => Y m * (2 * (ellK (1 - m) - (1 / 2 : ℝ) * Real.log (16 / m))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hY0.mul (ellK_one_sub_asymp.const_mul 2)
  have hT4 : Tendsto (fun m : ℝ => Y m * ((Y m - 1) * Real.log (m / 16))) (𝓝[>] 0) (𝓝 0) := by
    have hslope : Tendsto (fun m : ℝ => (Y m - Y 0) / m) (𝓝[>] 0) (𝓝 (Y1 0)) := by
      have hd := (hasDerivAt_Y (by norm_num : |(0 : ℝ)| < 1)).tendsto_slope_zero
      have hsub : (Set.Ioi (0 : ℝ)) ⊆ {0}ᶜ := fun x hx => ne_of_gt hx
      simpa [smul_eq_mul, div_eq_inv_mul] using hd.mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    have hmlog : Tendsto (fun m : ℝ => m * Real.log (m / 16)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun m : ℝ => m * Real.log m - m * Real.log 16) (𝓝[>] 0) (𝓝 (0 - 0 * Real.log 16)) :=
        tendsto_mul_log_zero.sub ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul_const _)
      simp only [zero_mul, sub_self] at h1
      refine h1.congr' (eventually_nhdsWithin_of_forall fun m (hm : 0 < m) => ?_)
      dsimp only
      rw [Real.log_div hm.ne' (by norm_num)]; ring
    have hprod : Tendsto (fun m : ℝ => ((Y m - Y 0) / m) * (m * Real.log (m / 16))) (𝓝[>] 0) (𝓝 (Y1 0 * 0)) :=
      hslope.mul hmlog
    simp only [mul_zero] at hprod
    have hprod' : Tendsto (fun m : ℝ => (Y m - 1) * Real.log (m / 16)) (𝓝[>] 0) (𝓝 0) := by
      refine hprod.congr' (eventually_nhdsWithin_of_forall fun m (hm : 0 < m) => ?_)
      rw [Y_zero]; field_simp [hm.ne']
    simpa using hY0.mul hprod'
  have hlim : Tendsto (fun m : ℝ => (b0 - Real.log 64) * Y m ^ 2 + (b1 + Real.pi) * (Y m * Y (1 - m)) +
      b2 * Y (1 - m) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hsum : Tendsto (fun m : ℝ => 6 * B (4 * m * (1 - m)) + Y m ^ 2 * Real.log (1 - m) +
        Y m * (2 * (ellK (1 - m) - (1 / 2 : ℝ) * Real.log (16 / m))) +
        Y m * ((Y m - 1) * Real.log (m / 16))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hB0.add hT2).add hT3).add hT4
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with m hm
    have hcl := clausen_identity m hm
    have hqm := hquad m hm
    simp only [F0] at hqm
    have hk := ellK_eq_half_pi_mul_Y (m := 1 - m) (by linarith [hm.2]) (by linarith [hm.1])
    change ellK (1 - m) = (Real.pi / 2) * Y (1 - m) at hk
    have hm0 : 0 < m := hm.1
    have h1m : 0 < 1 - m := by linarith [hm.2]
    have hlog_z : Real.log (4 * m * (1 - m)) = Real.log 4 + Real.log m + Real.log (1 - m) := by
      rw [Real.log_mul (by positivity) h1m.ne', Real.log_mul (by norm_num) hm0.ne']
    have hlog_16m : Real.log (16 / m) = Real.log 16 - Real.log m := Real.log_div (by norm_num) hm0.ne'
    have hlog_m16 : Real.log (m / 16) = Real.log m - Real.log 16 := Real.log_div hm0.ne' (by norm_num)
    have hlog_64 : Real.log 64 = Real.log 4 + Real.log 16 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [hk, hlog_16m, hlog_m16]
    have hcomb : 6 * B (4 * m * (1 - m)) + Y m ^ 2 * Real.log (1 - m) +
        Y m * (2 * (Real.pi / 2 * Y (1 - m) - 1 / 2 * (Real.log 16 - Real.log m))) +
        Y m * ((Y m - 1) * (Real.log m - Real.log 16)) =
        (Y m ^ 2 * (Real.log 4 + Real.log m + Real.log (1 - m)) + 6 * B (4 * m * (1 - m))) -
        (Real.log 4 + Real.log 16) * Y m ^ 2 + Real.pi * (Y m * Y (1 - m)) := by ring
    have hqm' : Y m ^ 2 * Real.log (4 * m * (1 - m)) + 6 * B (4 * m * (1 - m)) =
        b0 * Y m ^ 2 + b1 * (Y m * Y (1 - m)) + b2 * Y (1 - m) ^ 2 := by
      rw [hcl] at hqm; exact hqm
    rw [hcomb, ← hlog_z, hqm', ← hlog_64]
    ring
  obtain ⟨hb0, hb1, hb2⟩ := quad_coeffs_zero_of_tendsto_zero hY0 Y_one_sub_tendsto_atTop hlim
  intro m hm
  have hqm := hquad m hm
  simp only [F0] at hqm
  rw [hqm, show b0 = Real.log 64 by linarith, show b1 = -Real.pi by linarith, hb2]
  ring

theorem main_proof :
    HasSum
      (fun k : ℕ =>
        ((harmonic (2 * k) : ℝ) - (harmonic k : ℝ)) *
          ((Nat.choose (2 * k) k : ℝ) ^ 3 / (256 : ℝ) ^ k))
      (((Real.log 256 - Real.sqrt 3 * Real.pi) / 6) *
        ((Real.sqrt 3 * Real.Gamma (1 / 3) ^ 6) /
          (4 * Real.rpow 2 (2 / 3) * Real.pi ^ 4))) := by
  let m0 : ℝ := (2 - Real.sqrt 3) / 4
  have hsqrt3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hm0_mem : m0 ∈ Ioo (0 : ℝ) (1 / 2) := by
    simp only [m0, mem_Ioo]; exact ⟨by linarith, by linarith⟩
  have h1m0 : 1 - m0 = (2 + Real.sqrt 3) / 4 := by simp only [m0]; ring
  have hz0 : 4 * m0 * (1 - m0) = 1 / 4 := by
    simp only [m0]; nlinarith [hsq3]
  have hgr := guillera_rogers_identity m0 hm0_mem
  have hcl := clausen_identity m0 hm0_mem
  rw [hcl, hz0] at hgr
  have hK1 := ellK_eq_half_pi_mul_Y (m := m0) hm0_mem.1.le (by linarith [hm0_mem.2])
  have hK2 := ellK_eq_half_pi_mul_Y (m := 1 - m0) (by linarith [hm0_mem.2]) (by linarith [hm0_mem.1])
  change ellK m0 = (Real.pi / 2) * Y m0 at hK1
  change ellK (1 - m0) = (Real.pi / 2) * Y (1 - m0) at hK2
  have hY1_eq : Y m0 = 2 / Real.pi * ellK ((2 - Real.sqrt 3) / 4) := by
    have hpi := Real.pi_pos.ne'
    change ellK ((2 - Real.sqrt 3) / 4) = (Real.pi / 2) * Y m0 at hK1
    field_simp [hpi] at hK1 ⊢; linarith
  have hY2_eq : Y (1 - m0) = Real.sqrt 3 * Y m0 := by
    have hK2' : ellK ((2 + Real.sqrt 3) / 4) = (Real.pi / 2) * Y (1 - m0) := by
      rw [← h1m0]; exact hK2
    rw [singular_ellK_ratio] at hK2'
    change ellK ((2 - Real.sqrt 3) / 4) = (Real.pi / 2) * Y m0 at hK1
    rw [hK1] at hK2'
    have hne : Real.pi / 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    linarith
  have hY1_sq : Y m0 ^ 2 = (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 6) / (4 * Real.rpow 2 (2 / 3) * Real.pi ^ 4) := by
    rw [hY1_eq]; exact singular_ellK_sq
  have hlog256 : Real.log 64 - Real.log (1 / 4 : ℝ) = Real.log 256 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hB_val : B (1 / 4) =
      ((Real.log 256 - Real.sqrt 3 * Real.pi) / 6) *
        ((Real.sqrt 3 * Real.Gamma (1 / 3) ^ 6) / (4 * Real.rpow 2 (2 / 3) * Real.pi ^ 4)) := by
    rw [hY2_eq] at hgr
    have h6 : 6 * B (1 / 4) = (Real.log 64 - Real.log (1 / 4 : ℝ) - Real.sqrt 3 * Real.pi) * Y m0 ^ 2 := by
      linarith
    rw [hlog256, hY1_sq] at h6
    linarith
  have hterm : (fun k : ℕ => ((harmonic (2 * k) : ℝ) - (harmonic k : ℝ)) *
        ((Nat.choose (2 * k) k : ℝ) ^ 3 / (256 : ℝ) ^ k)) =
      (fun k : ℕ => hdiff k * c k ^ 3 * (1 / 4 : ℝ) ^ k) := by
    ext k
    simp only [hdiff, c, div_pow, one_div, inv_pow]
    have h4 : ((4 : ℝ) ^ k) ^ 3 * (4 : ℝ) ^ k = (256 : ℝ) ^ k := by
      rw [← pow_mul, ← pow_add, show k * 3 + k = 4 * k by ring, pow_mul]
      norm_num
    field_simp [show (4 : ℝ) ^ k ≠ 0 by positivity, show (256 : ℝ) ^ k ≠ 0 by positivity]
    rw [← h4]; ring
  have hsum : Summable (fun k : ℕ => hdiff k * c k ^ 3 * (1 / 4 : ℝ) ^ k) :=
    summable_poly_bound (C := 1) (d := 1) (fun n => by
      rw [abs_of_nonneg (mul_nonneg (hdiff_nonneg n) (pow_nonneg (c_pos n).le 3))]
      have h1 := hdiff_le n; have h2 := c_cube_le_one n; have h0 := hdiff_nonneg n; nlinarith)
      (by norm_num)
  rw [hterm, ← hB_val]
  exact hsum.hasSum

end Mo507693Proof

theorem OMA.solution : type_of% @OMA.S_mo_507693.main :=
  Mo507693Proof.main_proof
