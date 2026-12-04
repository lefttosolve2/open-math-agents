import OMAReductions.R_OeisA87455_conjecture_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA87455_conjecture_R1_H1_R1.H1 := by
  intro h q₀ q₁ q₂ hq1 hq2 hzero
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlog10_pos : (0 : ℝ) < Real.log 10 := Real.log_pos (by norm_num)
  have hlogb : Real.logb 10 (Real.sqrt 3) = Real.log 3 / (2 * Real.log 10) := by
    rw [Real.logb, Real.log_sqrt (by norm_num)]
    ring
  set D : ℤ := (q₀.den : ℤ) * (q₁.den : ℤ) * (q₂.den : ℤ)
  have hD_pos : (0 : ℤ) < D := by
    have h0 : (0 : ℤ) < q₀.den := by exact_mod_cast q₀.pos
    have h1 : (0 : ℤ) < q₁.den := by exact_mod_cast q₁.pos
    have h2 : (0 : ℤ) < q₂.den := by exact_mod_cast q₂.pos
    positivity
  set a0 : ℤ := q₀.num * (q₁.den : ℤ) * (q₂.den : ℤ)
  set b0 : ℤ := q₁.num * (q₀.den : ℤ) * (q₂.den : ℤ)
  set c0 : ℤ := q₂.num * (q₀.den : ℤ) * (q₁.den : ℤ)
  have hq0_eq : (a0 : ℝ) = (D : ℝ) * (q₀ : ℝ) := by
    have hq : (q₀ : ℝ) = (q₀.num : ℝ) / (q₀.den : ℝ) := q₀.cast_def
    have hd : (q₀.den : ℝ) ≠ 0 := by exact_mod_cast q₀.den_nz
    simp only [a0, D, hq]
    push_cast
    field_simp [hd]
  have hq1_eq : (b0 : ℝ) = (D : ℝ) * (q₁ : ℝ) := by
    have hq : (q₁ : ℝ) = (q₁.num : ℝ) / (q₁.den : ℝ) := q₁.cast_def
    have hd : (q₁.den : ℝ) ≠ 0 := by exact_mod_cast q₁.den_nz
    simp only [b0, D, hq]
    push_cast
    field_simp [hd]
  have hq2_eq : (c0 : ℝ) = (D : ℝ) * (q₂ : ℝ) := by
    have hq : (q₂ : ℝ) = (q₂.num : ℝ) / (q₂.den : ℝ) := q₂.cast_def
    have hd : (q₂.den : ℝ) ≠ 0 := by exact_mod_cast q₂.den_nz
    simp only [c0, D, hq]
    push_cast
    field_simp [hd]
  have hb0_ne : b0 ≠ 0 := by
    have hnum : q₁.num ≠ 0 := Rat.num_ne_zero.mpr hq1
    have hd0 : (q₀.den : ℤ) ≠ 0 := by exact_mod_cast q₀.den_nz
    have hd2 : (q₂.den : ℤ) ≠ 0 := by exact_mod_cast q₂.den_nz
    exact mul_ne_zero (mul_ne_zero hnum hd0) hd2
  have hc0_ne : c0 ≠ 0 := by
    have hnum : q₂.num ≠ 0 := Rat.num_ne_zero.mpr hq2
    have hd0 : (q₀.den : ℤ) ≠ 0 := by exact_mod_cast q₀.den_nz
    have hd1 : (q₁.den : ℤ) ≠ 0 := by exact_mod_cast q₁.den_nz
    exact mul_ne_zero (mul_ne_zero hnum hd0) hd1
  have hrel0 : (a0 : ℝ) * (2 * Real.log 10 * Real.pi) +
      (b0 : ℝ) * (Real.log 3 * Real.pi) +
      (c0 : ℝ) * (2 * Real.log 10 * Real.arctan (Real.sqrt 2)) = 0 := by
    rw [hq0_eq, hq1_eq, hq2_eq]
    rw [hlogb] at hzero
    have hmul : (D : ℝ) * (2 * Real.log 10 * Real.pi) *
        ((q₀ : ℝ) + (q₁ : ℝ) * (Real.log 3 / (2 * Real.log 10)) +
          (q₂ : ℝ) * (Real.arctan (Real.sqrt 2) / Real.pi)) = 0 := by
      rw [hzero, mul_zero]
    have hsimp : (D : ℝ) * (2 * Real.log 10 * Real.pi) *
        ((q₀ : ℝ) + (q₁ : ℝ) * (Real.log 3 / (2 * Real.log 10)) +
          (q₂ : ℝ) * (Real.arctan (Real.sqrt 2) / Real.pi)) =
        (D : ℝ) * (q₀ : ℝ) * (2 * Real.log 10 * Real.pi) +
          (D : ℝ) * (q₁ : ℝ) * (Real.log 3 * Real.pi) +
          (D : ℝ) * (q₂ : ℝ) * (2 * Real.log 10 * Real.arctan (Real.sqrt 2)) := by
      field_simp [hlog10_pos.ne', hpi_pos.ne']
    linarith
  rcases lt_or_gt_of_ne hc0_ne with hlt | hgt
  · apply h (-a0) (-b0) (-c0) (neg_ne_zero.mpr hb0_ne) (by omega)
    push_cast
    linarith
  · exact h a0 b0 c0 hb0_ne hgt hrel0
