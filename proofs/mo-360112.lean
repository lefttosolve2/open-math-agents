import OMAStatements.S_mo_360112

open OMA.S_mo_360112

namespace OMA.X_mo_360112

private noncomputable def g (z : ℂ) : ℂ := (z - z^2 / 2) / 9
private noncomputable def f (z : ℂ) : ℂ := Complex.exp (g z)

private lemma fder (z : ℂ) : HasDerivAt f (((1-z)/9)*f z) z := by
  have h := ((hasDerivAt_id z).sub (((hasDerivAt_id z).pow 2).div_const 2)).div_const 9
  have hg : HasDerivAt g ((1-z)/9) z := by
    convert h using 1 <;> (try rfl) <;> simp [g] <;> ring
  exact hg.cexp.congr_deriv (mul_comm _ _)

private lemma f_re (θ : ℝ) :
    (g (E θ)).re = (Real.cos θ - (2 * Real.cos θ ^ 2 - 1) / 2) / 9 := by
  have hE : E θ ^ 2 = E (2*θ) := by
    unfold E
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [show (g (E θ)).re = ((E θ).re - (E θ ^ 2).re / 2) / 9 by simp [g], hE]
  simp only [E, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul]

private lemma log_der (θ : ℝ) :
    E θ * deriv f (E θ) / f (E θ) = (E θ - E θ^2)/9 := by
  rw [(fder _).deriv]
  have hf : f (E θ) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hf]
  <;> ring

end OMA.X_mo_360112

open OMA.X_mo_360112

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360112.main) := by
  intro h
  let θ₀ := Real.pi / 3
  have hgmax : (g (E θ₀)).re = 1/12 := by
    rw [f_re, show Real.cos θ₀ = 1/2 from Real.cos_pi_div_three]
    norm_num
  have hmax (θ : ℝ) : ‖f (E θ)‖ ≤ ‖f (E θ₀)‖ := by
    simp only [f, Complex.norm_exp, hgmax]
    apply Real.exp_le_exp.mpr
    rw [f_re]
    nlinarith [sq_nonneg (Real.cos θ - 1/2)]
  have hZ (θ : ℝ) : (E θ).re = Real.cos θ := by simp [E]
  have hsin (θ : ℝ) : (E θ).im = Real.sin θ := by simp [E]
  have hre (θ : ℝ) :
      (E θ * deriv f (E θ) / f (E θ)).re =
        (Real.cos θ - (Real.cos θ^2 - Real.sin θ^2))/9 := by
    rw [log_der, pow_two]
    simp [Complex.div_re, Complex.normSq_apply, Complex.mul_re, hZ, hsin]
    <;> ring
  have him : (E θ₀ * deriv f (E θ₀) / f (E θ₀)).im = 0 := by
    rw [log_der, pow_two]
    simp [Complex.div_im, Complex.normSq_apply, Complex.mul_im, hZ, hsin,
      show Real.cos θ₀ = 1/2 from Real.cos_pi_div_three]
    <;> ring
  have hr : 0 ≤ (E θ₀ * deriv f (E θ₀) / f (E θ₀)).re := by
    rw [hre, show Real.cos θ₀ = 1/2 from Real.cos_pi_div_three]
    nlinarith [sq_nonneg (Real.sin θ₀)]
  have hb (θ : ℝ) : (E θ * deriv f (E θ) / f (E θ)).re ≤ 1/8 := by
    rw [hre]
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ - 1/4)]
  have H := h f θ₀ (1/8) ⟨2, by norm_num, fun z _ => (fder z).differentiableAt.differentiableWithinAt⟩
    (fun _ _ => Complex.exp_ne_zero _) hmax (by norm_num) him hr hb Real.pi
  have hEpi : E Real.pi = -1 := Complex.exp_pi_mul_I
  have hder : ‖deriv f (E Real.pi)‖ = (2/9) * Real.exp (-1/6) := by
    rw [hEpi, (fder _).deriv, norm_mul]
    norm_num [f,g,Complex.norm_exp, Complex.div_re, Complex.normSq_apply]
  rw [hder, show ‖f (E θ₀)‖ = Real.exp (1/12) by rw [f, Complex.norm_exp, hgmax]] at H
  have hH := mul_le_mul_of_nonneg_right H (Real.exp_pos (1/6)).le
  have he₁ : Real.exp (-1/6) * Real.exp (1/6) = 1 := by rw [← Real.exp_add]; norm_num
  have he₂ : Real.exp (1/12) * Real.exp (1/6) = Real.exp (1/4) := by rw [← Real.exp_add]; norm_num
  rw [mul_assoc, mul_assoc, he₁, he₂, mul_one] at hH
  have hbound := Real.exp_bound_div_one_sub_of_interval' (x := 1/4) (by norm_num) (by norm_num)
  norm_num at hbound
  linarith
