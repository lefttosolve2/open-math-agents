import OMAStatements.S_arxiv_2311_04347

open OMA.S_arxiv_2311_04347

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_04347.main := by
  intro α scale s hα hscale hs
  have hscale0 : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hscale.ne'
  let z : ℂ := s + ((α : ℂ) - 1)
  have hz : 0 < z.re := by
    change 0 < s.re + (α - 1)
    linarith
  change mellin (fun t : ℝ => (t : ℂ) ^ ((α : ℂ) - 1) •
    (Real.exp (-(t / scale)) : ℂ) / ((scale : ℂ) ^ (α : ℂ) * Complex.Gamma α)) s = _
  rw [mellin_div_const, mellin_cpow_smul]
  have harg (t : ℝ) : t / scale = t * scale⁻¹ := div_eq_mul_inv t scale
  simp_rw [harg]
  rw [mellin_comp_mul_right (fun t => (Real.exp (-t) : ℂ)) z (inv_pos.mpr hscale)]
  rw [← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral hz]
  have hscalePow : ((scale⁻¹ : ℝ) : ℂ) ^ (-z) = (scale : ℂ) ^ z := by
    rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hscale.le, ← Complex.cpow_neg, neg_neg]
  have hpow : (scale : ℂ) ^ z = (scale : ℂ) ^ (s - 1) * (scale : ℂ) ^ (α : ℂ) := by
    rw [show z = s - 1 + (α : ℂ) by dsimp [z]; ring, Complex.cpow_add _ _ hscale0]
  have hΓ : z = (α : ℂ) + s - 1 := by dsimp [z]; ring
  have hnonzero : (scale : ℂ) ^ (α : ℂ) ≠ 0 :=
    fun h => hscale0 ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hGamma : Complex.Gamma (α : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using hα)
  rw [hscalePow, smul_eq_mul, hpow, hΓ]
  field_simp [hnonzero, hGamma]
  <;> ring
