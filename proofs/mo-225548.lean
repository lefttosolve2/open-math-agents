import OMAStatements.S_mo_225548

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z h
  have hfactor : ((1 + k ^ 2 : ℝ) : ℂ) * z ^ 2 = 1 := by
    calc
      ((1 + k ^ 2 : ℝ) : ℂ) * z ^ 2 = z ^ 2 + ((k : ℂ) * z) ^ 2 := by
        rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
        ring
      _ = 1 := sub_eq_zero.mp h
  have hpos : 0 < 1 + k ^ 2 := by positivity
  have him := congrArg Complex.im hfactor
  rw [Complex.im_ofReal_mul, Complex.one_im, pow_two z, Complex.mul_im,
    mul_comm z.im z.re, ← two_mul] at him
  have hcross : 2 * (z.re * z.im) = 0 :=
    (mul_eq_zero.mp him).resolve_left (ne_of_gt hpos)
  have hprod : z.re * z.im = 0 := (mul_eq_zero.mp hcross).resolve_left (by norm_num)
  by_contra hne
  have hre : z.re = 0 := (mul_eq_zero.mp hprod).resolve_right hne
  have hreal := congrArg Complex.re hfactor
  rw [Complex.re_ofReal_mul, Complex.one_re, pow_two z, Complex.mul_re,
    hre, zero_mul, zero_sub] at hreal
  have hnonpos : (1 + k ^ 2) * -(z.im * z.im) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hpos.le (neg_nonpos.mpr (mul_self_nonneg z.im))
  rw [hreal] at hnonpos
  exact (not_le_of_gt zero_lt_one) hnonpos
