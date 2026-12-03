import OMAStatements.S_arxiv_2311_04347

open Complex
open OMA.S_arxiv_2311_04347

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_04347.main := by
  intro α scale s hα hscale hs
  let u : ℂ := s + ((α : ℂ) - 1)
  have hu : 0 < u.re := by
    simp [u, add_re, sub_re]
    linarith
  let f : ℝ → ℂ := fun x => (Real.exp (-x) : ℂ)
  change mellin (fun t => (t : ℂ) ^ ((α : ℂ) - 1) • f (t / scale) /
    ((scale : ℂ) ^ (α : ℂ) * Gamma α)) s = _
  rw [mellin_div_const, mellin_cpow_smul]
  change mellin (fun t => f (t * scale⁻¹)) u /
    ((scale : ℂ) ^ (α : ℂ) * Gamma α) = _
  rw [mellin_comp_mul_right f u (inv_pos.mpr hscale),
    ← GammaIntegral_eq_mellin, ← Gamma_eq_integral hu]
  simp only [smul_eq_mul, ofReal_inv, inv_cpow_ofReal_nonneg hscale.le, cpow_neg, inv_inv]
  have hscale' : (scale : ℂ) ≠ 0 := ofReal_ne_zero.mpr hscale.ne'
  have hpow : (scale : ℂ) ^ u =
      (scale : ℂ) ^ (s - 1) * (scale : ℂ) ^ (α : ℂ) := by
    rw [show u = (s - 1) + (α : ℂ) by dsimp [u]; ring, cpow_add _ _ hscale']
  have harg : u = (α : ℂ) + s - 1 := by dsimp [u]; ring
  rw [hpow, harg]
  have hn : (scale : ℂ) ^ (α : ℂ) ≠ 0 := by
    rw [cpow_def_of_ne_zero hscale']
    exact exp_ne_zero _
  have hg : Gamma (α : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hα)
  field_simp
