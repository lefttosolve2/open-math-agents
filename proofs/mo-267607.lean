import OMAStatements.S_mo_267607

open OMA.S_mo_267607 in
theorem OMA.solution : type_of% @OMA.S_mo_267607.main := by
  intro lam
  constructor
  · constructor
    · intro h; have := h 1 1; norm_num [V] at this; linarith
    · intro h x y
      unfold V
      nlinarith [sq_nonneg (x^2-y^2),mul_nonneg (sub_nonneg.mpr h) (mul_nonneg (sq_nonneg x) (sq_nonneg y))]
  · intro h M
    have hd : 0 < lam-2 := by linarith
    let x := |M|/(lam-2)+1
    have hx : 1 ≤ x := by dsimp [x]; linarith [div_nonneg (abs_nonneg M) hd.le]
    have hx' : 0 ≤ x := by linarith
    have h4 : x ≤ x^4 := by simpa using pow_le_pow_right₀ hx (show 1 ≤ 4 by decide)
    have he : (lam-2)*x = |M|+(lam-2) := by dsimp [x]; field_simp [hd.ne'] <;> ring
    refine ⟨x,x,?_⟩
    unfold V
    nlinarith [mul_le_mul_of_nonneg_left h4 hd.le, neg_abs_le M]
