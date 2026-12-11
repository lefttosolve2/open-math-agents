import OMAStatements.S_mo_395201

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_395201.main := by
  rintro ⟨f, σ₀, h⟩
  let σ : ℝ := max (σ₀ + 1) 1
  have hσ_gt : σ₀ < σ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hσ_ge : 1 ≤ σ := le_max_right _ _
  have hσ_pos : 0 < σ := by linarith
  let s₀ : ℂ := (σ : ℂ)
  have hs₀_re : σ₀ < s₀.re := by simpa [s₀] using hσ_gt
  have hint₀ := (h s₀ hs₀_re).1
  let M : ℝ := ∫ t in Set.Ioi (0 : ℝ), ‖Complex.exp (-(s₀ * t)) * f t‖
  have hM_nonneg : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  let y : ℝ := max σ (max 1 (8 * M + 8))
  have hy_ge_σ : σ ≤ y := le_max_left _ _
  have hy_ge_1 : 1 ≤ y := le_trans (le_max_left _ _) (le_max_right _ _)
  have hy_ge_M : 8 * M + 8 ≤ y := le_trans (le_max_right _ _) (le_max_right _ _)
  have hy_pos : 0 < y := by linarith
  let s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = y := by simp [s]
  have hs_gt : σ₀ < s.re := by rw [hs_re]; exact hσ_gt
  have hspec := (h s hs_gt).2
  have hnorm_eq : ∀ t : ℝ, ‖Complex.exp (-(s * t)) * f t‖ = ‖Complex.exp (-(s₀ * t)) * f t‖ := by
    intro t
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre : (-(s * (t : ℂ))).re = (-(s₀ * (t : ℂ))).re := by
      simp [s, s₀]
    rw [hre]
  have hle_M : ‖Complex.sin s / s ^ (1 / 2 : ℂ)‖ ≤ M := by
    rw [← hspec]
    calc ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(s * t)) * f t‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), ‖Complex.exp (-(s * t)) * f t‖ :=
          norm_integral_le_integral_norm _
      _ = M := by simp_rw [hnorm_eq]; rfl
  have hs_ne : s ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [s] at this
    linarith
  have hpow_norm : ‖s ^ (1 / 2 : ℂ)‖ = ‖s‖ ^ ((1 / 2 : ℂ).re) := by
    rw [Complex.norm_cpow_of_ne_zero hs_ne]
    simp
  have hpow_re : (1 / 2 : ℂ).re = (1 / 2 : ℝ) := by norm_num
  rw [hpow_re] at hpow_norm
  have hs_norm_le : ‖s‖ ≤ 2 * y := by
    calc ‖s‖ = ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ := rfl
      _ ≤ ‖(σ : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |σ| + |y| := by simp
      _ = σ + y := by rw [abs_of_pos hσ_pos, abs_of_pos hy_pos]
      _ ≤ 2 * y := by linarith
  have hden_pos : 0 < ‖s ^ (1 / 2 : ℂ)‖ := by
    rw [hpow_norm]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hs_ne) _
  have hden_le : ‖s ^ (1 / 2 : ℂ)‖ ≤ 2 * y := by
    rw [hpow_norm]
    have h2y_ge1 : (1 : ℝ) ≤ 2 * y := by linarith
    calc ‖s‖ ^ (1 / 2 : ℝ) ≤ (2 * y) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hs_norm_le (by norm_num)
      _ ≤ (2 * y) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2y_ge1 (by norm_num)
      _ = 2 * y := Real.rpow_one _
  have hsin_lb : y ^ 2 / 4 ≤ ‖Complex.sin s‖ := by
    have hsin_def : Complex.sin s = (Complex.exp (-s * Complex.I) - Complex.exp (s * Complex.I)) * Complex.I / 2 := rfl
    rw [hsin_def, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    have hrev : ‖Complex.exp (-s * Complex.I)‖ - ‖Complex.exp (s * Complex.I)‖ ≤
        ‖Complex.exp (-s * Complex.I) - Complex.exp (s * Complex.I)‖ :=
      norm_sub_norm_le _ _
    have he1 : ‖Complex.exp (-s * Complex.I)‖ = Real.exp y := by
      rw [Complex.norm_exp]
      congr 1
      simp [s]
    have he2 : ‖Complex.exp (s * Complex.I)‖ = Real.exp (-y) := by
      rw [Complex.norm_exp]
      congr 1
      simp [s]
    have hexp_ge : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
      have h3 := Real.sum_le_exp_of_nonneg (le_of_lt hy_pos) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h3
      linarith
    have hexp_neg_le : Real.exp (-y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    rw [he1, he2] at hrev
    linarith
  rw [norm_div] at hle_M
  have hdiv_ge : y / 8 ≤ ‖Complex.sin s‖ / ‖s ^ (1 / 2 : ℂ)‖ := by
    rw [le_div_iff₀ hden_pos]
    have : y / 8 * ‖s ^ (1 / 2 : ℂ)‖ ≤ y / 8 * (2 * y) := by
      exact mul_le_mul_of_nonneg_left hden_le (by positivity)
    linarith
  linarith
