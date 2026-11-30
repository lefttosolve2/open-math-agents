import OMAStatements.S_mo_207095

open Set intervalIntegral

private theorem beta_subst (m : ℕ) :
    (Complex.betaIntegral ((((m : ℝ) + 1) / 4 : ℝ) : ℂ) (1/2)).re =
      4 * ∫ x in (0 : ℝ)..1, x ^ m / Real.sqrt (1 - x ^ 4) := by
  let a : ℝ := ((m : ℝ) + 1) / 4
  let g (t : ℝ) := t ^ (a - 1) * (1 - t) ^ (-(1/2) : ℝ)
  have hβ : Complex.betaIntegral (a : ℂ) (1/2) =
      Complex.ofReal (∫ t in (0 : ℝ)..1, g t) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    apply integral_congr_Ioo_of_le zero_le_one
    intro t ht
    change (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ (1/2 - 1) = (g t : ℂ)
    simp only [g, Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le), Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [show (1/2 - 1 : ℂ) = -(1/2) by ring]
  change (Complex.betaIntegral (a : ℂ) (1/2)).re = _
  rw [hβ, Complex.ofReal_re]
  have h := integral_comp_mul_deriv_of_deriv_nonneg (a := (0 : ℝ)) (b := 1)
    (f := fun x => x ^ 4) (f' := fun x => 4 * x ^ 3) (g := g)
    ((continuous_id.pow 4).continuousOn)
    (fun x _ => by simpa using hasDerivAt_pow 4 x)
    (fun x hx => by
      have hx0 : 0 ≤ x := (by simpa using hx.1 : 0 < x).le
      positivity)
  rw [zero_pow (by decide : 4 ≠ 0), one_pow] at h
  rw [← h, ← integral_const_mul]
  apply integral_congr_Ioo_of_le zero_le_one
  intro x hx
  have hx4 : 0 ≤ 1 - x ^ 4 := sub_nonneg.mpr (pow_le_one₀ hx.1.le hx.2.le)
  have he : 4 * (a - 1) + 3 = (m : ℝ) := by dsimp [a]; ring
  have hpow : (x ^ 4) ^ (a - 1) * x ^ 3 = x ^ m := by
    rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx.1.le,
      ← Real.rpow_natCast x 3, ← Real.rpow_add hx.1]
    norm_num
    rw [he, Real.rpow_natCast]
  simp only [Function.comp_apply, g, Real.sqrt_eq_rpow, Real.rpow_neg hx4, div_eq_mul_inv]
  calc
    _ = 4 * ((x ^ 4) ^ (a - 1) * x ^ 3) * ((1 - x ^ 4) ^ (2⁻¹ : ℝ))⁻¹ := by ac_rfl
    _ = _ := by rw [hpow]; ac_rfl

private theorem beta_gamma (a : ℝ) (ha : 0 < a) :
    Real.Gamma (a + 1/2) * (Complex.betaIntegral (a : ℂ) (1/2)).re =
      Real.Gamma a * Real.Gamma (1/2) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ))
    (t := (1/2 : ℂ)) (by simpa using ha) (by norm_num)
  have hh : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hh, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at h
  have hre := congrArg Complex.re h
  simpa [Complex.mul_re] using hre.symm

theorem OMA.solution : type_of% @OMA.S_mo_207095.main := by
  have hb0 := beta_subst 0
  have hb2 := beta_subst 2
  norm_num at hb0 hb2
  have hg0 := beta_gamma (1/4) (by norm_num)
  have hg2 := beta_gamma (3/4) (by norm_num)
  rw [show (1/4 : ℝ) + 1/2 = 3/4 by norm_num] at hg0
  rw [show (3/4 : ℝ) + 1/2 = 1/4 + 1 by norm_num,
    Real.Gamma_add_one (s := (1/4 : ℝ)) (by norm_num)] at hg2
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one] at hg0 hg2
  simp only [one_div] at ⊢
  rw [hb0, Real.Gamma_one_half_eq] at hg0
  rw [hb2, Real.Gamma_one_half_eq] at hg2
  have h1 : Real.Gamma (1/4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h3 : Real.Gamma (3/4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hp := Real.sq_sqrt Real.pi_pos.le
  have hmul := congrArg₂ (· * ·) hg0 hg2
  have hcancel : Real.Gamma (1/4) * Real.Gamma (3/4) *
      (4 * ((∫ x in (0 : ℝ)..1, (Real.sqrt (1 - x ^ 4))⁻¹) *
      (∫ x in (0 : ℝ)..1, x ^ 2 / Real.sqrt (1 - x ^ 4)))) =
      Real.Gamma (1/4) * Real.Gamma (3/4) * Real.pi := by
    rw [← hp]
    linear_combination hmul
  have := mul_left_cancel₀ (mul_ne_zero h1 h3) hcancel
  linarith
