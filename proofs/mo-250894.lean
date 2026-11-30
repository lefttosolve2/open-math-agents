import OMAStatements.S_mo_250894

open MeasureTheory
open scoped ContDiff ENat

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_250894.main := by
  rintro ⟨C, hC, hBound⟩
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let a := ∫ x, f x ^ 2
  let b := ∫ x, deriv (⇑f) x ^ 2
  have ha : 0 < a := by
    have hCont : Continuous (fun x => f x ^ 2) := f.continuous.pow 2
    have hComp : HasCompactSupport (fun x => f x ^ 2) := by
      simp only [pow_two]
      change HasCompactSupport ((⇑f) * (⇑f))
      exact f.hasCompactSupport.mul_right
    apply integral_pos_of_integrable_nonneg_nonzero (x := 0) hCont
      (hCont.integrable_of_hasCompactSupport hComp) (fun x => sq_nonneg (f x))
    have hf : f 0 = 1 := f.one_of_mem_closedBall (by norm_num [f])
    simp [hf]
  have hb : 0 ≤ b := integral_nonneg fun x => sq_nonneg (deriv (⇑f) x)
  let R := 1 + C * b / a
  have hR : 1 ≤ R := le_add_of_nonneg_right (div_nonneg (mul_nonneg hC.le hb) ha.le)
  have hRpos : 0 < R := by linarith
  let u (x : ℝ) := f (R⁻¹ * x)
  have hu : ContDiff ℝ ∞ u := by
    change ContDiff ℝ ∞ (⇑f ∘ fun x => R⁻¹ * x)
    have hScale : ContDiff ℝ ∞ (fun x : ℝ => R⁻¹ * x) := contDiff_const.mul contDiff_id
    exact (f.contDiff : ContDiff ℝ ∞ (⇑f)).comp hScale
  have huSupp : HasCompactSupport u := by
    change HasCompactSupport (fun x : ℝ => f (R⁻¹ • x))
    exact f.hasCompactSupport.comp_smul (c := R⁻¹) (inv_ne_zero hRpos.ne')
  have huVal : (∫ x, u x ^ 2) = R * a := by
    change (∫ x, (fun z => f z ^ 2) (R⁻¹ * x)) = _
    have hScale (g : ℝ → ℝ) : (∫ x, g (R⁻¹ * x)) = R * ∫ x, g x := by
      simpa only [abs_of_pos hRpos, smul_eq_mul] using Measure.integral_comp_inv_mul_left g R
    exact hScale (fun z => f z ^ 2)
  have huDer (x : ℝ) : deriv u x = deriv (⇑f) (R⁻¹ * x) * R⁻¹ := by
    have hf : Differentiable ℝ (⇑f) := (f.contDiff : ContDiff ℝ ∞ (⇑f)).differentiable (by simp)
    change deriv (⇑f ∘ HMul.hMul R⁻¹) x = _
    simpa only [mul_one] using
      ((hf (R⁻¹ * x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul R⁻¹)).deriv
  have huEnergy : (∫ x, deriv u x ^ 2) = b / R := by
    simp_rw [huDer, mul_pow]
    rw [integral_mul_const]
    change (∫ x, (fun z => deriv (⇑f) z ^ 2) (R⁻¹ * x)) * (R⁻¹)^2 = _
    have hScale (g : ℝ → ℝ) : (∫ x, g (R⁻¹ * x)) = R * ∫ x, g x := by
      simpa only [abs_of_pos hRpos, smul_eq_mul] using Measure.integral_comp_inv_mul_left g R
    rw [hScale (fun z => deriv (⇑f) z ^ 2)]
    change R * b * (R⁻¹)^2 = b / R
    field_simp
  have h := hBound u hu huSupp
  rw [huVal, huEnergy] at h
  have hab : R * a = a + C * b := by
    dsimp only [R]
    field_simp
  have hbR : 0 ≤ b / R := div_nonneg hb hRpos.le
  have hcR : C * (b / R) ≤ C * b :=
    mul_le_mul_of_nonneg_left (div_le_self hb hR) hC.le
  linarith
