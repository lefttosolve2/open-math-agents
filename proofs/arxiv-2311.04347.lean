import OMAStatements.S_arxiv_2311_04347

open OMA.S_arxiv_2311_04347

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_04347.main := by
  intro α scale s hα hscale hre
  have h1 : mellin (gammaWeight α scale) s =
      mellin (fun t : ℝ => (t : ℂ) ^ ((α : ℂ) - 1) • (Real.exp (-(scale⁻¹ * t)) : ℂ)) s /
        ((scale : ℂ) ^ (α : ℂ) * Complex.Gamma α) := by
    have hfun : gammaWeight α scale = fun t : ℝ =>
        ((t : ℂ) ^ ((α : ℂ) - 1) • (Real.exp (-(scale⁻¹ * t)) : ℂ)) /
          ((scale : ℂ) ^ (α : ℂ) * Complex.Gamma α) := by
      funext t
      unfold gammaWeight
      simp only [smul_eq_mul, div_eq_inv_mul]
    rw [hfun, mellin_div_const]
  rw [h1, mellin_cpow_smul]
  have hcomp := mellin_comp_mul_left (fun u : ℝ => (Real.exp (-u) : ℂ)) (s + ((α : ℂ) - 1))
    (inv_pos.2 hscale)
  rw [hcomp]
  have hgam : mellin (fun u : ℝ => (Real.exp (-u) : ℂ)) (s + ((α : ℂ) - 1)) =
      Complex.Gamma ((α : ℂ) + s - 1) := by
    have heq_arg : s + ((α : ℂ) - 1) = (α : ℂ) + s - 1 := by ring
    rw [heq_arg, ← Complex.GammaIntegral_eq_mellin]
    have hpos_re : 0 < ((α : ℂ) + s - 1).re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
      linarith
    exact (Complex.Gamma_eq_integral hpos_re).symm
  rw [hgam, smul_eq_mul]
  have hscale_ne : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hscale.ne'
  have hpow_inv : ((scale⁻¹ : ℝ) : ℂ) ^ (-(s + ((α : ℂ) - 1))) =
      (scale : ℂ) ^ (s - 1) * (scale : ℂ) ^ (α : ℂ) := by
    rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite, if_neg (by
      rw [Complex.arg_ofReal_of_nonneg hscale.le]; exact Real.pi_ne_zero.symm),
      Complex.cpow_neg, inv_inv]
    have hsum : s + ((α : ℂ) - 1) = (s - 1) + (α : ℂ) := by ring
    rw [hsum, Complex.cpow_add _ _ hscale_ne]
  rw [hpow_inv]
  have hscale_pow_ne : (scale : ℂ) ^ (α : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h0, -⟩
    exact hscale_ne h0
  field_simp [hscale_pow_ne]
