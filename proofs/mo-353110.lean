import OMAStatements.S_mo_353110

open Complex
open scoped ComplexConjugate

private lemma coordinate_sq_le {a b x y : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : b * x = a * y) : x ^ 2 ≤ y ^ 2 := by
  have hb : 0 ≤ b := ha.le.trans hab
  have hxy : |x| ≤ |y| := by
    apply le_of_mul_le_mul_left _ ha
    calc
      a * |x| ≤ b * |x| := mul_le_mul_of_nonneg_right hab (abs_nonneg x)
      _ = a * |y| := by
        simpa only [abs_mul, abs_of_nonneg hb, abs_of_nonneg ha.le]
          using congrArg abs h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hxy 2

-- The negative imaginary coordinate matches the conjugate parametrization of the ellipse.
private noncomputable def ellipseCenter (r α p : ℝ) : ℂ :=
  ⟨(1 + p) * (r * Real.cos α), -((1 - p) * (r * Real.sin α))⟩

private def ellipsePolynomial (w : ℂ) (p : ℝ) (z : ℂ) : ℂ :=
  1 - w * z + (p : ℂ) * z ^ 2

private lemma ellipsePolynomial_mul_conj (w z : ℂ) (p : ℝ) :
    conj z * ellipsePolynomial w p z =
      conj z - w * (normSq z : ℂ) + (p : ℂ) * (normSq z : ℂ) * z := by
  rw [normSq_eq_conj_mul_self, ellipsePolynomial]
  ring

private lemma ellipsePolynomial_ne_zero {r α p : ℝ} (hr : |r| < 1) (hp : |p| < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ellipsePolynomial (ellipseCenter r α p) p z ≠ 0 := by
  intro h
  have hz0 : z ≠ 0 := by
    intro he
    simp [he, ellipsePolynomial] at h
  -- Multiplying a putative zero by its conjugate gives separate real equations.
  set s := normSq z
  have h' : conj z - ellipseCenter r α p * (s : ℂ) + (p : ℂ) * (s : ℂ) * z = 0 := by
    rw [← ellipsePolynomial_mul_conj, h, mul_zero]
  have hre : (1 + p * s) * z.re = (1 + p) * (s * (r * Real.cos α)) := by
    have hh := congrArg Complex.re h'
    simp only [sub_re, add_re, mul_re, mul_im, conj_re, ofReal_re, ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero, ellipseCenter, zero_re] at hh
    linarith only [hh]
  have him : (1 - p * s) * z.im = (1 - p) * (s * (r * Real.sin α)) := by
    have hh := congrArg Complex.im h'
    simp only [sub_im, add_im, mul_re, mul_im, conj_im, ofReal_re, ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero, zero_add, ellipseCenter, zero_im] at hh
    linarith only [hh]
  have hb := abs_lt.mp hp
  set ρ := ‖z‖
  have hρ0 : 0 < ρ := norm_pos_iff.mpr hz0
  have hsρ : s = ρ ^ 2 := normSq_eq_norm_sq _
  have hpρlo : -1 ≤ p * ρ := by
    nlinarith only [mul_nonneg (show 0 ≤ 1 + p by linarith) hρ0.le, hz]
  have hpρhi : p * ρ ≤ 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1 - p by linarith) hρ0.le, hz]
  -- The semiaxes at radius ρ are bounded below by ρ times the boundary semiaxes
  -- in these rescaled equations.
  have h₁ : z.re ^ 2 ≤ (ρ * (r * Real.cos α)) ^ 2 := by
    have ha : 0 < ρ * (1 + p) := mul_pos hρ0 (by linarith)
    have hle : ρ * (1 + p) ≤ 1 + p * s := by
      rw [hsρ]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hpρhi)]
    exact coordinate_sq_le ha hle (by rw [hsρ] at hre ⊢; linear_combination hre)
  have h₂ : z.im ^ 2 ≤ (ρ * (r * Real.sin α)) ^ 2 := by
    have ha : 0 < ρ * (1 - p) := mul_pos hρ0 (by linarith)
    have hle : ρ * (1 - p) ≤ 1 - p * s := by
      rw [hsρ]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1 + p * ρ by linarith)]
    exact coordinate_sq_le ha hle (by rw [hsρ] at him ⊢; linear_combination him)
  have hsum : ρ ^ 2 ≤ ρ ^ 2 * r ^ 2 := calc
    ρ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← hsρ]
      change normSq z = _
      rw [normSq_apply]
      ring
    _ ≤ (ρ * (r * Real.cos α)) ^ 2 + (ρ * (r * Real.sin α)) ^ 2 := add_le_add h₁ h₂
    _ = ρ ^ 2 * r ^ 2 := by
      calc
        _ = ρ ^ 2 * r ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
        _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hr2 : r ^ 2 < 1 := by
    simpa [sq_abs] using pow_lt_pow_left₀ hr (abs_nonneg r) (by decide : (2 : ℕ) ≠ 0)
  have hlt := mul_lt_mul_of_pos_left hr2 (pow_pos hρ0 2)
  exact (not_lt_of_ge hsum) (by simpa using hlt)

private lemma ellipse_integrand (r α p θ : ℝ) :
    OMA.S_mo_353110.f r α p θ =
      2 * Real.log ‖ellipsePolynomial (ellipseCenter r α p) p (circleMap 0 1 θ)‖ := by
  let z := circleMap 0 1 θ
  let g := ellipsePolynomial (ellipseCenter r α p) p z
  have hn : ‖z‖ = 1 := by simp [z, norm_circleMap_zero]
  have hs : normSq z = 1 := by simp [normSq_eq_norm_sq, hn]
  have he : conj z * g = conj z - ellipseCenter r α p + (p : ℂ) * z := by
    simp [g, ellipsePolynomial_mul_conj, hs]
  have hre : z.re = Real.cos θ := by simp [z, circleMap_zero_re]
  have him : z.im = Real.sin θ := by simp [z, circleMap_zero_im]
  have hnorm : ‖conj z * g‖ = ‖g‖ := by rw [norm_mul, norm_conj, hn, one_mul]
  change OMA.S_mo_353110.f r α p θ = 2 * Real.log ‖g‖
  calc
    OMA.S_mo_353110.f r α p θ = Real.log (‖conj z * g‖ ^ 2) := by
      rw [Complex.sq_norm, he]
      unfold OMA.S_mo_353110.f
      congr 1
      simp only [normSq_apply, sub_re, add_re, mul_re, sub_im, add_im, mul_im,
        ofReal_re, ofReal_im, conj_re, conj_im, zero_mul, add_zero,
        sub_zero, ellipseCenter, hre, him]
      ring
    _ = 2 * Real.log ‖g‖ := by
      rw [hnorm]
      simp [Real.log_pow]

theorem OMA.solution : type_of% @OMA.S_mo_353110.main := by
  intro r α p hr hp
  let g := ellipsePolynomial (ellipseCenter r α p) p
  have hA : AnalyticOnNhd ℂ g (Metric.closedBall 0 |(1 : ℝ)|) := by
    intro z _
    dsimp [g, ellipsePolynomial]
    exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).add
      (analyticAt_const.mul (analyticAt_id.pow 2))
  have hZ : ∀ z ∈ Metric.closedBall (0 : ℂ) |(1 : ℝ)|, g z ≠ 0 := by
    intro z hz
    exact ellipsePolynomial_ne_zero hr hp (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  -- The circle mean of the log norm is its value at the center.
  have hav := hA.circleAverage_log_norm_of_ne_zero hZ
  rw [Real.circleAverage_def] at hav
  have hi : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖g (circleMap 0 1 θ)‖) = 0 := by
    simpa [smul_eq_mul, show g 0 = 1 by simp [g, ellipsePolynomial], Real.pi_ne_zero] using hav
  simp_rw [ellipse_integrand]
  rw [intervalIntegral.integral_const_mul, hi, mul_zero]
