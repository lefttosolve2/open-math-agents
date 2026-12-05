import OMAStatements.S_mo_194317

theorem OMA.solution : type_of% @OMA.S_mo_194317.main := by
  refine ⟨fun s => 2 * riemannZeta (2 * s), fun s => 2 * completedRiemannZeta (2 * s),
    ?_, fun s => rfl, ?_, ?_⟩
  · intro s hs
    have h1 : 1 < (2 * s).re := by simp; linarith
    show 2 * riemannZeta (2 * s) = _
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hx : (0:ℝ) ≤ ((n:ℝ) + 1) := by positivity
    have hn : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have : (((n : ℂ) + 1) ^ (2 : ℕ)) ^ s = ((n : ℂ) + 1) ^ (2 * s) := by
      rw [hn, sq, Complex.mul_cpow_ofReal_nonneg hx hx, two_mul, Complex.cpow_add _ _ (by exact_mod_cast (by positivity : ((n:ℝ)+1) ≠ 0))]
    rw [this]; ring
  · intro s hs
    have h0 : 2 * s ≠ 0 := by
      intro h; have : s = 0 := by simpa using h
      rw [this] at hs; simp at hs; linarith
    show 2 * completedRiemannZeta (2 * s) = (2 * s).Gammaℝ * (2 * riemannZeta (2 * s))
    rw [riemannZeta_def_of_ne_zero h0]
    have : (2 * s).Gammaℝ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    field_simp
  · intro s
    have : 2 * (1 / 2 - s) = 1 - 2 * s := by ring
    simp only [this, completedRiemannZeta_one_sub]
