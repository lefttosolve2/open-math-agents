import OMAStatements.S_mo_277864

theorem OMA.solution : type_of% @OMA.S_mo_277864.main := by
  intro n k ℓ hk hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans hk hkn)
  have hθ_sin_ne : Real.sin (Real.pi * k / n) ≠ 0 := by
    apply Real.sin_ne_zero_iff.mpr
    intro m hm
    have hpos : 0 < Real.pi * (k : ℝ) / (n : ℝ) := by positivity
    have hlt : Real.pi * (k : ℝ) / (n : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hn_pos]
      have hkn' : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
      nlinarith [Real.pi_pos]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
    have hm_lt : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hm1 : 0 < m := by exact_mod_cast hm_pos
    have hm2 : m < 1 := by exact_mod_cast hm_lt
    omega
  have hnorm_sub_exp : ∀ t : ℝ, ‖(1 : ℂ) - Complex.exp (2 * t * Complex.I)‖ = 2 * |Real.sin t| := by
    intro t
    have h1 : (1 : ℂ) - Complex.exp (2 * t * Complex.I) =
        Complex.exp (t * Complex.I) * (Complex.exp (-(t * Complex.I)) - Complex.exp (t * Complex.I)) := by
      have ha : (t : ℂ) * Complex.I + -((t : ℂ) * Complex.I) = 0 := by ring
      have hb : (t : ℂ) * Complex.I + (t : ℂ) * Complex.I = 2 * (t : ℂ) * Complex.I := by ring
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, ha, hb, Complex.exp_zero]
    rw [h1, norm_mul]
    have hexp_norm : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    rw [hexp_norm, one_mul]
    have hsin : Complex.exp (-(t * Complex.I)) - Complex.exp (t * Complex.I) =
        -(2 * Complex.I * Complex.sin t) := by
      rw [Complex.sin]
      have hne : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
      field_simp [hne]
      linear_combination (Complex.exp (-(t * Complex.I)) - Complex.exp (t * Complex.I)) * Complex.I_sq
    have hsin_c : Complex.sin (t : ℂ) = (Real.sin t : ℂ) := (Complex.ofReal_sin t).symm
    rw [hsin, hsin_c, norm_neg, norm_mul, norm_mul, (by norm_num : ‖(2 : ℂ)‖ = 2),
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) ^ k
  have hsum_eq : (∑ j ∈ Finset.range ℓ, Complex.exp (2 * Real.pi * Complex.I / n) ^ (j * k)) =
      ∑ j ∈ Finset.range ℓ, ω ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, mul_comm j k]
  rw [hsum_eq]
  have hω_eq : ω = Complex.exp (2 * ((Real.pi * k / n : ℝ) : ℂ) * Complex.I) := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    have h0 : ‖(1 : ℂ) - ω‖ = 0 := by rw [h1, sub_self, norm_zero]
    rw [hω_eq, hnorm_sub_exp] at h0
    have hs0 : Real.sin (Real.pi * k / n) = 0 := by
      have : |Real.sin (Real.pi * k / n)| = 0 := by linarith
      exact abs_eq_zero.mp this
    exact hθ_sin_ne hs0
  have hgeom : (∑ j ∈ Finset.range ℓ, ω ^ j) * (ω - 1) = ω ^ ℓ - 1 := geom_sum_mul ω ℓ
  have hgeom' : (∑ j ∈ Finset.range ℓ, ω ^ j) = (1 - ω ^ ℓ) / (1 - ω) := by
    have hne : (1 : ℂ) - ω ≠ 0 := sub_ne_zero.mpr hω_ne1.symm
    rw [eq_div_iff hne]
    linear_combination -hgeom
  rw [hgeom', norm_div]
  have hωℓ_eq : ω ^ ℓ = Complex.exp (2 * ((Real.pi * ℓ * k / n : ℝ) : ℂ) * Complex.I) := by
    rw [hω_eq, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hωℓ_eq, hω_eq, hnorm_sub_exp, hnorm_sub_exp]
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), div_pow, sq_abs, sq_abs, ← div_pow]
