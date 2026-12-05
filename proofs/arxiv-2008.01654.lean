import OMAStatements.S_arxiv_2008_01654

open Real Set MeasureTheory

lemma key_deriv {d u : ℝ} (hu : u ∈ Ioo 0 d) :
    HasDerivAt (fun u => arcsin ((2*u - d)/d))
      (u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ)) u := by
  obtain ⟨h0, h1⟩ := hu
  have hd : 0 < d := by linarith
  have hx1 : (2*u - d)/d ≠ -1 := by
    rw [Ne, div_eq_iff hd.ne']; intro h; linarith
  have hx2 : (2*u - d)/d ≠ 1 := by
    rw [Ne, div_eq_iff hd.ne']; intro h; linarith
  have hin : HasDerivAt (fun u : ℝ => (2*u - d)/d) (2/d) u := by
    have := ((hasDerivAt_id u).const_mul 2).sub_const d |>.div_const d
    simpa using this
  have := (hasDerivAt_arcsin hx1 hx2).comp u hin
  refine this.congr_deriv ?_
  have hdu : 0 < d - u := by linarith
  have e : 1 - ((2*u - d)/d)^2 = (2 / d)^2 * (u * (d - u)) := by
    field_simp; ring
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    Real.sqrt_mul h0.le, Real.rpow_neg h0.le, Real.rpow_neg hdu.le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have : 0 < √u := Real.sqrt_pos.mpr h0
  have : 0 < √(d-u) := Real.sqrt_pos.mpr hdu
  field_simp

lemma key_int {d : ℝ} (hd : 0 < d) :
    ∫ u in Ioo 0 d, u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ) = π := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le]
  have hcont : ContinuousOn (fun u : ℝ => arcsin ((2*u - d)/d)) (Icc 0 d) :=
    (by fun_prop : Continuous (fun u : ℝ => arcsin ((2*u - d)/d))).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd.le hcont
    (fun u hu => key_deriv hu)]
  · have h1 : (2*d - d)/d = 1 := by field_simp; ring
    have h2 : (2*0 - d)/d = -1 := by field_simp; ring
    simp only [h1, h2, arcsin_one, arcsin_neg]; ring
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le]
    exact intervalIntegral.integrableOn_deriv_of_nonneg hcont (fun u hu => key_deriv hu)
      (fun u hu => by have := hu.1; have := hu.2; positivity)

lemma half_val (d : ℝ) :
    OMA.S_arxiv_2008_01654.halfSpikeIntegral d = if 0 < d then √π else 0 := by
  unfold OMA.S_arxiv_2008_01654.halfSpikeIntegral
  split_ifs with h
  · rw [key_int h, Real.Gamma_one_half_eq]
    have : 0 < √π := Real.sqrt_pos.mpr pi_pos
    rw [div_eq_iff this.ne', Real.mul_self_sqrt pi_pos.le]
  · rw [Ioo_eq_empty (by linarith)]; simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_01654.main := by
  intro c x t
  rw [half_val, half_val]
  constructor
  · simp only [sub_pos]
  · simp only [sub_pos]
