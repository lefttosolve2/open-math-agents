import OMAStatements.S_mo_482613

namespace OMA.S_mo_482613_proof

open MeasureTheory Set Filter
open scoped Topology FourierTransform Real

private noncomputable def tent (u : ℝ) : ℂ :=
  Complex.ofReal (max (0 : ℝ) (1 - |u|))

private lemma continuous_tent : Continuous tent := by
  unfold tent
  exact Complex.continuous_ofReal.comp
    (continuous_const.max (continuous_const.sub continuous_abs))

private lemma norm_tent_le (u : ℝ) : ‖tent u‖ ≤ 1 := by
  unfold tent
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
  exact max_le zero_le_one (by linarith [abs_nonneg u])

private lemma tent_eq_zero_of_one_le_abs {u : ℝ} (hu : 1 ≤ |u|) : tent u = 0 := by
  unfold tent
  have h : 1 - |u| ≤ 0 := by linarith
  rw [max_eq_left h, Complex.ofReal_zero]

private lemma tent_of_mem_Icc_neg_one_zero {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 0) :
    tent u = 1 + (u : ℂ) := by
  unfold tent
  have habs : |u| = -u := abs_of_nonpos hu.2
  have hnonneg : 0 ≤ 1 - |u| := by linarith [hu.1, habs]
  rw [max_eq_right hnonneg, habs, sub_neg_eq_add]
  push_cast
  rfl

private lemma tent_of_mem_Icc_zero_one {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    tent u = 1 - (u : ℂ) := by
  unfold tent
  have habs : |u| = u := abs_of_nonneg hu.1
  have hnonneg : 0 ≤ 1 - |u| := by linarith [hu.2, habs]
  rw [max_eq_right hnonneg, habs]
  push_cast
  rfl

private lemma integrable_tent : Integrable tent := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' continuous_tent.aestronglyMeasurable ?_
  filter_upwards with u
  by_cases hu : |u| ≤ 1
  · have hsq : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu]
    have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
    calc ‖tent u‖ ≤ 1 := norm_tent_le u
      _ ≤ 2 * (1 + u ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos]
        linarith
  · push_neg at hu
    rw [tent_eq_zero_of_one_le_abs hu.le, norm_zero]
    positivity

private lemma hasDerivAt_ofReal_id (u : ℝ) :
    HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) u := by
  simpa using (hasDerivAt_id u).ofReal_comp

private lemma integral_one_add_mul_cexp {c : ℂ} (hc : c ≠ 0) :
    ∫ u : ℝ in (-1 : ℝ)..0, Complex.exp (c * (u : ℂ)) * (1 + (u : ℂ)) =
      (1 / c - 1 / c ^ 2) + (1 / c ^ 2) * Complex.exp (-c) := by
  let F : ℝ → ℂ := fun u => ((1 + (u : ℂ)) / c - 1 / c ^ 2) * Complex.exp (c * (u : ℂ))
  have hderiv : ∀ u ∈ uIcc (-1 : ℝ) 0,
      HasDerivAt F (Complex.exp (c * (u : ℂ)) * (1 + (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => (1 + (x : ℂ)) / c - 1 / c ^ 2) (1 / c) u :=
      (((hasDerivAt_ofReal_id u).const_add (1 : ℂ)).div_const c).sub_const (1 / c ^ 2)
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
        (Complex.exp (c * (u : ℂ)) * (c * 1)) u :=
      ((hasDerivAt_ofReal_id u).const_mul c).cexp
    refine (h1.fun_mul h2).congr_deriv ?_
    field
  have hint : IntervalIntegrable
      (fun u : ℝ => Complex.exp (c * (u : ℂ)) * (1 + (u : ℂ))) volume (-1) 0 := by
    apply Continuous.intervalIntegrable
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (continuous_const.add Complex.continuous_ofReal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  simp only [Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one, add_zero, mul_zero,
    Complex.exp_zero, mul_one, add_neg_cancel, zero_div, zero_sub, mul_neg]
  ring

private lemma integral_one_sub_mul_cexp {c : ℂ} (hc : c ≠ 0) :
    ∫ u : ℝ in (0 : ℝ)..1, Complex.exp (c * (u : ℂ)) * (1 - (u : ℂ)) =
      (1 / c ^ 2) * Complex.exp c - (1 / c + 1 / c ^ 2) := by
  let G : ℝ → ℂ := fun u => ((1 - (u : ℂ)) / c + 1 / c ^ 2) * Complex.exp (c * (u : ℂ))
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G (Complex.exp (c * (u : ℂ)) * (1 - (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => (1 - (x : ℂ)) / c + 1 / c ^ 2) (-(1 : ℂ) / c) u :=
      (((hasDerivAt_ofReal_id u).const_sub (1 : ℂ)).div_const c).add_const (1 / c ^ 2)
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
        (Complex.exp (c * (u : ℂ)) * (c * 1)) u :=
      ((hasDerivAt_ofReal_id u).const_mul c).cexp
    refine (h1.fun_mul h2).congr_deriv ?_
    field
  have hint : IntervalIntegrable
      (fun u : ℝ => Complex.exp (c * (u : ℂ)) * (1 - (u : ℂ))) volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (continuous_const.sub Complex.continuous_ofReal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [G]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_self, zero_div, zero_add,
    mul_one, sub_zero, mul_zero, Complex.exp_zero]

private lemma fourier_tent_eq_intervalIntegral (y : ℝ) :
    𝓕 tent y = ∫ u : ℝ in (-1 : ℝ)..1,
      Complex.exp (Complex.ofReal (-2 * Real.pi * u * y) * Complex.I) * tent u := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [smul_eq_mul]
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro u hu
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hu
  have hlt : |u| < 1 := by
    by_contra hge
    push_neg at hge
    exact hu.2 (tent_eq_zero_of_one_le_abs hge)
  rcases abs_lt.mp hlt with ⟨h1, h2⟩
  exact ⟨h1, h2.le⟩

private lemma norm_fourier_tent_le_two (y : ℝ) : ‖𝓕 tent y‖ ≤ 2 := by
  rw [fourier_tent_eq_intervalIntegral]
  have hbound : ∀ u ∈ uIoc (-1 : ℝ) 1,
      ‖Complex.exp (Complex.ofReal (-2 * Real.pi * u * y) * Complex.I) * tent u‖ ≤ 1 := by
    intro u _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_tent_le u
  calc ‖∫ u : ℝ in (-1 : ℝ)..1,
        Complex.exp (Complex.ofReal (-2 * Real.pi * u * y) * Complex.I) * tent u‖
      ≤ 1 * |(1 : ℝ) - (-1)| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = 2 := by norm_num

private lemma fourier_tent_zero : 𝓕 tent 0 = 1 := by
  rw [fourier_tent_eq_intervalIntegral]
  have hzero : ∫ u : ℝ in (-1 : ℝ)..1,
      Complex.exp (Complex.ofReal (-2 * Real.pi * u * 0) * Complex.I) * tent u =
      ∫ u : ℝ in (-1 : ℝ)..1, tent u := by
    apply intervalIntegral.integral_congr
    intro u _
    simp
  rw [hzero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_tent.intervalIntegrable (-1) 0) (continuous_tent.intervalIntegrable 0 1)]
  have hleft : ∫ u : ℝ in (-1 : ℝ)..0, tent u = ∫ u : ℝ in (-1 : ℝ)..0, (1 + (u : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hu
    exact tent_of_mem_Icc_neg_one_zero hu
  have hright : ∫ u : ℝ in (0 : ℝ)..1, tent u = ∫ u : ℝ in (0 : ℝ)..1, (1 - (u : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    exact tent_of_mem_Icc_zero_one hu
  rw [hleft, hright]
  have hI1 : ∫ u : ℝ in (-1 : ℝ)..0, (1 + (u : ℂ)) = (1 / 2 : ℂ) := by
    have hd : ∀ u ∈ uIcc (-1 : ℝ) 0,
        HasDerivAt (fun x : ℝ => (x : ℂ) + (x : ℂ) * (x : ℂ) / 2) (1 + (u : ℂ)) u := by
      intro u _
      have h1 := hasDerivAt_ofReal_id u
      refine (h1.fun_add ((h1.fun_mul h1).div_const 2)).congr_deriv ?_
      ring
    have hi : IntervalIntegrable (fun u : ℝ => 1 + (u : ℂ)) volume (-1) 0 :=
      (continuous_const.add Complex.continuous_ofReal).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    push_cast
    norm_num
  have hI2 : ∫ u : ℝ in (0 : ℝ)..1, (1 - (u : ℂ)) = (1 / 2 : ℂ) := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => (x : ℂ) - (x : ℂ) * (x : ℂ) / 2) (1 - (u : ℂ)) u := by
      intro u _
      have h1 := hasDerivAt_ofReal_id u
      refine (h1.fun_sub ((h1.fun_mul h1).div_const 2)).congr_deriv ?_
      ring
    have hi : IntervalIntegrable (fun u : ℝ => 1 - (u : ℂ)) volume 0 1 :=
      (continuous_const.sub Complex.continuous_ofReal).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    push_cast
    norm_num
  rw [hI1, hI2]
  norm_num

private lemma fourier_tent_of_ne_zero {y : ℝ} (hy : y ≠ 0) :
    𝓕 tent y =
      (Complex.exp (Complex.ofReal (-2 * Real.pi * y) * Complex.I) +
        Complex.exp (-(Complex.ofReal (-2 * Real.pi * y) * Complex.I)) - 2) /
        (Complex.ofReal (-2 * Real.pi * y) * Complex.I) ^ 2 := by
  set c : ℂ := Complex.ofReal (-2 * Real.pi * y) * Complex.I with hc_def
  have hc : c ≠ 0 := by
    rw [hc_def]
    apply mul_ne_zero _ Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hy)
  have hexp : ∀ u : ℝ,
      Complex.ofReal (-2 * Real.pi * u * y) * Complex.I = c * (u : ℂ) := by
    intro u
    rw [hc_def]
    push_cast
    ring
  rw [fourier_tent_eq_intervalIntegral]
  simp_rw [hexp]
  have hcont : Continuous (fun u : ℝ => Complex.exp (c * (u : ℂ)) * tent u) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      continuous_tent
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hleft :
      ∫ u : ℝ in (-1 : ℝ)..0, Complex.exp (c * (u : ℂ)) * tent u =
      ∫ u : ℝ in (-1 : ℝ)..0, Complex.exp (c * (u : ℂ)) * (1 + (u : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hu
    dsimp only
    rw [tent_of_mem_Icc_neg_one_zero hu]
  have hright :
      ∫ u : ℝ in (0 : ℝ)..1, Complex.exp (c * (u : ℂ)) * tent u =
      ∫ u : ℝ in (0 : ℝ)..1, Complex.exp (c * (u : ℂ)) * (1 - (u : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    dsimp only
    rw [tent_of_mem_Icc_zero_one hu]
  rw [hleft, hright, integral_one_add_mul_cexp hc, integral_one_sub_mul_cexp hc]
  field

private lemma norm_fourier_tent_le_inv_sq {y : ℝ} (hy : y ≠ 0) :
    ‖𝓕 tent y‖ ≤ 1 / y ^ 2 := by
  rw [fourier_tent_of_ne_zero hy]
  set c : ℂ := Complex.ofReal (-2 * Real.pi * y) * Complex.I with hc_def
  have hnorm_exp1 : ‖Complex.exp c‖ = 1 := Complex.norm_exp_ofReal_mul_I (-2 * Real.pi * y)
  have hnorm_exp2 : ‖Complex.exp (-c)‖ = 1 := by
    have hneg : -c = Complex.ofReal (2 * Real.pi * y) * Complex.I := by
      rw [hc_def]
      push_cast
      ring
    rw [hneg]
    exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * y)
  have hnum : ‖Complex.exp c + Complex.exp (-c) - 2‖ ≤ 4 := by
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by
      rw [show (2 : ℂ) = Complex.ofReal 2 by norm_num, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    calc ‖Complex.exp c + Complex.exp (-c) - 2‖
        ≤ ‖Complex.exp c + Complex.exp (-c)‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
      _ ≤ (‖Complex.exp c‖ + ‖Complex.exp (-c)‖) + ‖(2 : ℂ)‖ := by
          gcongr
          exact norm_add_le _ _
      _ = 4 := by
          rw [hnorm_exp1, hnorm_exp2, hnorm2]
          norm_num
  have hnorm_c : ‖c‖ = 2 * Real.pi * |y| := by
    rw [hc_def, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos Real.pi_pos]
  have hden : ‖c ^ 2‖ = 4 * Real.pi ^ 2 * y ^ 2 := by
    rw [norm_pow, hnorm_c, mul_pow, mul_pow, sq_abs]
    ring
  have hy2 : (0 : ℝ) < y ^ 2 := sq_pos_of_ne_zero hy
  have hden_pos : (0 : ℝ) < 4 * Real.pi ^ 2 * y ^ 2 := by positivity
  rw [norm_div, hden]
  calc ‖Complex.exp c + Complex.exp (-c) - 2‖ / (4 * Real.pi ^ 2 * y ^ 2)
      ≤ 4 / (4 * Real.pi ^ 2 * y ^ 2) := div_le_div_of_nonneg_right hnum hden_pos.le
    _ ≤ 1 / y ^ 2 := by
        rw [div_le_iff₀ hden_pos]
        have hEq : (1 / y ^ 2) * (4 * Real.pi ^ 2 * y ^ 2) = 4 * Real.pi ^ 2 := by
          field
        rw [hEq]
        nlinarith [Real.two_le_pi]

private lemma continuous_fourier_tent : Continuous (𝓕 tent) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ integrable_tent

private lemma integrable_fourier_tent : Integrable (𝓕 tent) := by
  refine (integrable_inv_one_add_sq.const_mul 4).mono'
    continuous_fourier_tent.aestronglyMeasurable ?_
  filter_upwards with y
  by_cases hy : |y| ≤ 1
  · have hsq : y ^ 2 ≤ 1 := by nlinarith [abs_le.mp hy]
    have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
    calc ‖𝓕 tent y‖ ≤ 2 := norm_fourier_tent_le_two y
      _ ≤ 4 * (1 + y ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos]
        linarith
  · push_neg at hy
    have hne : y ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hy
      linarith
    have h1 : (1 : ℝ) < y ^ 2 := by
      rcases lt_abs.mp hy with h | h <;> nlinarith
    have hy2 : (0 : ℝ) < y ^ 2 := sq_pos_of_ne_zero hne
    have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
    calc ‖𝓕 tent y‖ ≤ 1 / y ^ 2 := norm_fourier_tent_le_inv_sq hne
      _ ≤ 4 * (1 + y ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_div, inv_mul_eq_div, div_le_iff₀ hy2]
        linarith

private noncomputable def g (t : ℝ) : ℂ := tent (t + 2)

private lemma continuous_g : Continuous g :=
  continuous_tent.comp (continuous_id.add continuous_const)

private lemma integrable_g : Integrable g :=
  integrable_tent.comp_add_right 2

private lemma norm_g_le (t : ℝ) : ‖g t‖ ≤ 1 :=
  norm_tent_le (t + 2)

private lemma g_neg_two : g (-2) = 1 := by
  unfold g tent
  have h0 : max (0 : ℝ) (1 - |(-2 : ℝ) + 2|) = 1 := by norm_num
  rw [h0, Complex.ofReal_one]

private lemma g_eq_zero_of_pos {t : ℝ} (ht : 0 < t) : g t = 0 := by
  apply tent_eq_zero_of_one_le_abs
  rw [abs_of_pos (by linarith)]
  linarith

private lemma fourier_g_eq (y : ℝ) :
    𝓕 g y = Complex.exp (Complex.ofReal (4 * Real.pi * y) * Complex.I) * 𝓕 tent y := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp_rw [smul_eq_mul, g]
  rw [← integral_const_mul]
  rw [← integral_add_right_eq_self
    (fun t : ℝ => Complex.exp (Complex.ofReal (-2 * Real.pi * t * y) * Complex.I) * tent (t + 2))
    (-2 : ℝ)]
  congr 1
  ext t
  rw [show t + (-2) + 2 = t by ring, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma norm_fourier_g (y : ℝ) : ‖𝓕 g y‖ = ‖𝓕 tent y‖ := by
  rw [fourier_g_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma fourier_g_zero : 𝓕 g 0 = 1 := by
  rw [fourier_g_eq, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    fourier_tent_zero]

private lemma continuous_fourier_g : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ integrable_g

private lemma integrable_fourier_g : Integrable (𝓕 g) :=
  integrable_fourier_tent.congr' continuous_fourier_g.aestronglyMeasurable
    (Eventually.of_forall fun y => (norm_fourier_g y).symm)

private noncomputable def h : ℝ → ℂ := 𝓕⁻ g

private lemma h_eq_fourier_g_neg (y : ℝ) : h y = 𝓕 g (-y) :=
  Real.fourierInv_eq_fourier_neg g y

private lemma continuous_h : Continuous h := by
  have hfun : h = fun y => 𝓕 g (-y) := funext h_eq_fourier_g_neg
  rw [hfun]
  exact continuous_fourier_g.comp continuous_neg

private lemma integrable_h : Integrable h := by
  have hfun : h = fun y => 𝓕 g (-y) := funext h_eq_fourier_g_neg
  rw [hfun]
  exact integrable_fourier_g.comp_neg

private lemma norm_h_le (y : ℝ) : ‖h y‖ ≤ 2 := by
  rw [h_eq_fourier_g_neg, norm_fourier_g]
  exact norm_fourier_tent_le_two (-y)

private lemma h_zero : h 0 = 1 := by
  rw [h_eq_fourier_g_neg, neg_zero, fourier_g_zero]

private lemma fourier_h_eq_zero_of_pos {ξ : ℝ} (hξ : 0 < ξ) : 𝓕 h ξ = 0 := by
  have hinv : 𝓕 h ξ = g ξ :=
    congrFun (continuous_g.fourier_fourierInv_eq integrable_g integrable_fourier_g) ξ
  rw [hinv]
  exact g_eq_zero_of_pos hξ

private noncomputable def gauss (t : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2)

private lemma continuous_gauss : Continuous gauss := by
  unfold gauss
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))

private lemma integrable_gauss : Integrable gauss :=
  integrable_cexp_neg_mul_sq (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)

private lemma norm_gauss_le (t : ℝ) : ‖gauss t‖ ≤ 1 := by
  unfold gauss
  rw [norm_cexp_neg_mul_sq (Real.pi : ℂ) t, Complex.ofReal_re, Real.exp_le_one_iff]
  nlinarith [Real.pi_pos, sq_nonneg t]

private lemma gauss_zero : gauss 0 = 1 := by
  unfold gauss
  simp

private noncomputable def factor (d : ℕ) (i : Fin d) : ℝ → ℂ :=
  if i.val = 0 then g else if i.val = 1 then h else gauss

private lemma continuous_factor (d : ℕ) (i : Fin d) : Continuous (factor d i) := by
  unfold factor
  split_ifs
  · exact continuous_g
  · exact continuous_h
  · exact continuous_gauss

private lemma integrable_factor (d : ℕ) (i : Fin d) : Integrable (factor d i) := by
  unfold factor
  split_ifs
  · exact integrable_g
  · exact integrable_h
  · exact integrable_gauss

private lemma norm_factor_le (d : ℕ) (i : Fin d) (t : ℝ) : ‖factor d i t‖ ≤ 2 := by
  unfold factor
  split_ifs
  · exact (norm_g_le t).trans (by norm_num)
  · exact norm_h_le t
  · exact (norm_gauss_le t).trans (by norm_num)

private noncomputable def buildF (d : ℕ) (x : Fin d → ℝ) : ℂ :=
  ∏ i : Fin d, factor d i (x i)

private lemma main_proof :
    ∀ (d : ℕ), 2 ≤ d →
      ∃ (C : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℂ),
        IsOpen C ∧
        C.Nonempty ∧
        Convex ℝ C ∧
        (∀ t : ℝ, 0 < t → ∀ x ∈ C, t • x ∈ C) ∧
        Continuous f ∧
        MeasureTheory.Integrable f ∧
        (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) ∧
        (∃ x, f x ≠ 0) ∧
        (∀ x ∈ C, f x = 0) ∧
        (∀ ξ ∈ C,
          (∫ x : Fin d → ℝ,
            Complex.exp (Complex.ofReal (-2 * Real.pi * ∑ i : Fin d, x i * ξ i) * Complex.I) *
              f x) = 0) := by
  intro d hd
  let C : Set (Fin d → ℝ) := {x | ∀ i : Fin d, 0 < x i}
  refine ⟨C, buildF d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hC : C = Set.pi Set.univ (fun _ : Fin d => Set.Ioi (0 : ℝ)) := by
      ext x
      simp [C]
    rw [hC]
    exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
  · exact ⟨fun _ => 1, fun _ => zero_lt_one⟩
  · rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy i
    · have h1 : 0 < a * x i := mul_pos ha' (hx i)
      have h2 : 0 ≤ b * y i := mul_nonneg hb (hy i).le
      linarith
  · intro t ht x hx i
    exact mul_pos ht (hx i)
  · unfold buildF
    exact continuous_finsetProd Finset.univ fun i _ =>
      (continuous_factor d i).comp (continuous_apply i)
  · unfold buildF
    exact Integrable.fintype_prod (μ := fun _ : Fin d => volume) fun i => integrable_factor d i
  · refine ⟨(2 : ℝ) ^ d, fun x => ?_⟩
    unfold buildF
    calc ‖∏ i : Fin d, factor d i (x i)‖
        ≤ ∏ i : Fin d, ‖factor d i (x i)‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ _i : Fin d, (2 : ℝ) :=
          Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => norm_factor_le d i (x i))
      _ = (2 : ℝ) ^ d := by simp
  · refine ⟨fun i : Fin d => if i.val = 0 then (-2 : ℝ) else 0, ?_⟩
    have hone : ∀ i : Fin d, factor d i (if i.val = 0 then (-2 : ℝ) else 0) = 1 := by
      intro i
      unfold factor
      by_cases h0 : i.val = 0
      · simp [h0, g_neg_two]
      · by_cases h1 : i.val = 1
        · simp [h0, h1, h_zero]
        · simp [h0, h1, gauss_zero]
    unfold buildF
    simp_rw [hone]
    simp
  · intro x hx
    unfold buildF
    let i0 : Fin d := ⟨0, by omega⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    have hfac : factor d i0 (x i0) = g (x i0) := by
      unfold factor
      simp [i0]
    rw [hfac]
    exact g_eq_zero_of_pos (hx i0)
  · intro ξ hξ
    have hsplit : ∀ x : Fin d → ℝ,
        Complex.exp (Complex.ofReal (-2 * Real.pi * ∑ i : Fin d, x i * ξ i) * Complex.I) *
          buildF d x =
        ∏ i : Fin d,
          (Complex.exp (Complex.ofReal (-2 * Real.pi * x i * ξ i) * Complex.I) *
            factor d i (x i)) := by
      intro x
      unfold buildF
      have harg :
          Complex.ofReal (-2 * Real.pi * ∑ i : Fin d, x i * ξ i) * Complex.I =
          ∑ i : Fin d, Complex.ofReal (-2 * Real.pi * x i * ξ i) * Complex.I := by
        rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        ring
      rw [harg, Complex.exp_sum, ← Finset.prod_mul_distrib]
    simp_rw [hsplit]
    rw [integral_fintype_prod_volume_eq_prod
      (f := fun i (t : ℝ) =>
        Complex.exp (Complex.ofReal (-2 * Real.pi * t * ξ i) * Complex.I) * factor d i t)]
    let i1 : Fin d := ⟨1, by omega⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i1) ?_
    have hfac : ∀ t : ℝ, factor d i1 t = h t := by
      intro t
      unfold factor
      simp [i1]
    simp_rw [hfac]
    have hf : ∫ t : ℝ, Complex.exp (Complex.ofReal (-2 * Real.pi * t * ξ i1) * Complex.I) * h t =
        𝓕 h (ξ i1) := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      simp_rw [smul_eq_mul]
    rw [hf]
    exact fourier_h_eq_zero_of_pos (hξ i1)

end OMA.S_mo_482613_proof

theorem OMA.solution : type_of% @OMA.S_mo_482613.main :=
  OMA.S_mo_482613_proof.main_proof
