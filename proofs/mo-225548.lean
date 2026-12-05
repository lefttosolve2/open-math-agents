import OMAStatements.S_mo_225548

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z hz
  have hre : (z ^ 2 + ((k : ℂ) * z) ^ 2 - 1).re = 0 := by
    rw [hz]
    rfl
  have him : (z ^ 2 + ((k : ℂ) * z) ^ 2 - 1).im = 0 := by
    rw [hz]
    rfl
  simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.one_im] at hre him
  have hre' : (z.re ^ 2 - z.im ^ 2) * (1 + k ^ 2) = 1 := by linear_combination hre
  have him' : 2 * z.re * z.im * (1 + k ^ 2) = 0 := by linear_combination him
  have hkpos : 0 < 1 + k ^ 2 := by positivity
  have hdiff : 0 < z.re ^ 2 - z.im ^ 2 := by
    by_contra hle
    push_neg at hle
    have hmul : (z.re ^ 2 - z.im ^ 2) * (1 + k ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hkpos)
    linarith
  have hre_ne : z.re ≠ 0 := by
    intro h0
    rw [h0] at hdiff
    have hsq : 0 ≤ z.im ^ 2 := sq_nonneg z.im
    linarith
  have h1 : 2 * z.re * z.im = 0 := (mul_eq_zero.mp him').resolve_right (ne_of_gt hkpos)
  have h2 : 2 * z.re ≠ 0 := mul_ne_zero two_ne_zero hre_ne
  exact (mul_eq_zero.mp h1).resolve_left h2
