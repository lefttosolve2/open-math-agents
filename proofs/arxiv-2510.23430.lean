import OMAStatements.S_arxiv_2510_23430

open OMA.S_arxiv_2510_23430

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_23430.main := by
  intro p x y _ _ _ _ hy hxy
  have hy1 : 0 < 1 + y := by positivity
  have hYC : (1 + (y : ℂ)) ≠ 0 := by exact_mod_cast hy1.ne'
  constructor
  · intro z hz
    let q : ℂ := (y / (1 + y) : ℝ) * z
    let d : ℂ := ((y - x : ℝ) : ℂ) * z / (1 + (y : ℂ)) ^ 2
    have hratio : 0 ≤ y / (1 + y) := div_nonneg hy hy1.le
    have hq : ‖q‖ < 1 := by
      calc
        ‖q‖ = (y / (1 + y)) * ‖z‖ := by
          change ‖((↑(y / (1 + y)) : ℂ) * z)‖ = _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hratio]
        _ ≤ (y / (1 + y)) * 1 := mul_le_mul_of_nonneg_left hz hratio
        _ < 1 := by rw [mul_one]; exact (div_lt_one hy1).2 (by linarith)
    have h1q : 1 - q ≠ 0 := by
      intro hc
      have hq1 : q = 1 := (sub_eq_zero.mp hc).symm
      simp [hq1] at hq
    have hden_eq : 1 - (y : ℂ) * (z - 1) = (1 + (y : ℂ)) * (1 - q) := by
      unfold q
      push_cast
      field_simp
      ring
    have hs := (hasSum_geometric_of_norm_lt_one hq).mul_left d
    have hterm : (fun m : ℕ ↦ (coeff x y m : ℂ) * z ^ (m + 1)) =
        (fun m : ℕ ↦ d * q ^ m) := by
      funext m
      unfold coeff d q
      push_cast
      rw [pow_add (1 + (y : ℂ)) m 2, pow_succ, mul_pow, div_pow]
      field_simp [hYC, pow_ne_zero m hYC]
      ring
    have hsum : (1 - (x : ℂ) * (z - 1)) / (1 - (y : ℂ) * (z - 1)) -
        (1 + (x : ℂ)) / (1 + (y : ℂ)) = d * (1 - q)⁻¹ := by
      have hnum : (1 + (x : ℂ)) * q - (x : ℂ) * z =
          ((y : ℂ) - (x : ℂ)) * z / (1 + (y : ℂ)) := by
        unfold q
        push_cast
        field_simp [hYC]
        ring
      calc
        _ = ((1 + (x : ℂ)) * q - (x : ℂ) * z) / ((1 + (y : ℂ)) * (1 - q)) := by
          rw [hden_eq]
          field_simp [hYC, h1q]
          ring
        _ = _ := by
          rw [hnum]
          unfold d
          push_cast
          field_simp [hYC, h1q]
    rw [hterm, hsum]
    exact hs
  · intro m
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (pow_nonneg hy _)) (pow_nonneg hy1.le _)
