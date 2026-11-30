import OMAStatements.S_mo_2897

-- Credit: @Oceanswave
/-! Direct proof of `mo-2897`: explicit symmetric spin state `(a, b) ∈ ℂ²` achieving constant Heisenberg overlap `1 / 3`. -/

theorem OMA.solution : type_of% @OMA.S_mo_2897.main := by
  let r : ℝ := Real.sqrt 3
  have hr2 : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr1 : 1 < r := by nlinarith [Real.sqrt_nonneg 3]
  have hrpos : 0 < r := by linarith
  have hr0 : r ≠ 0 := hrpos.ne'
  let u : ℝ := Real.sqrt ((1 + 1 / r) / 2)
  let v : ℝ := Real.sqrt ((1 - 1 / r) / 4)
  have hu2 : u ^ 2 = (1 + 1 / r) / 2 := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = (1 - 1 / r) / 4 := Real.sq_sqrt (by have : 1 / r < 1 := (div_lt_one hrpos).mpr hr1; linarith)
  have hmul : 4 * (u ^ 2 * v ^ 2) = 1 / 3 := by
    rw [hu2, hv2, show (1 + 1 / r) / 2 * ((1 - 1 / r) / 4) = (1 - 1 / r ^ 2) / 8 by field_simp; ring, hr2]; norm_num
  have hsub : (u ^ 2 - 2 * v ^ 2) ^ 2 = 1 / 3 := by
    rw [hu2, hv2, show ((1 + 1 / r) / 2 - 2 * ((1 - 1 / r) / 4)) ^ 2 = 1 / r ^ 2 by field_simp; ring, hr2]
  refine ⟨⟨u, 0⟩, ⟨v, v⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Complex.normSq_apply]; linear_combination hu2 + 2 * hv2
  · simp only [Complex.star_def, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; linear_combination hmul
  · simp only [Complex.star_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; linear_combination hsub
  · simp only [Complex.star_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; linear_combination hmul
