import OMAStatements.S_arxiv_2601_07453

open OMA.S_arxiv_2601_07453

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_07453.main := by
  intro d a ha ξ
  have hb : 0 < ((a : ℂ) * (Real.pi : ℂ)).re := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos ha Real.pi_pos
  have hcoeff : -(a : ℂ) * (Real.pi : ℂ) = -((a : ℂ) * (Real.pi : ℂ)) :=
    neg_mul _ _
  rw [hcoeff, fourier_gaussian_innerProductSpace hb]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha₀ : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hbase : (Real.pi : ℂ) / ((a : ℂ) * (Real.pi : ℂ)) = (a : ℂ)⁻¹ := by
    field_simp [hπ, ha₀]
  have hexp : -(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 /
      ((a : ℂ) * (Real.pi : ℂ)) = -(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2 / (a : ℂ) := by
    field_simp [hπ, ha₀]
  rw [hbase, hexp, Complex.inv_cpow_ofReal_nonneg ha.le, ← one_div]
  simp
