import OMAStatements.S_mo_271217

-- Credit: @dogaozden

open OMA.S_mo_271217 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_271217.main := by
  have e1 : ∀ x : ℚ, x ≠ 0 → ffd 1 x = 2 := by
    intro x hx; simp only [ffd, descPochhammer_one, eval_X]; field_simp; ring
  have e2 : ∀ x : ℚ, x ≠ 0 → ffd 2 x = -2 := by
    intro x hx; simp only [ffd, descPochhammer_succ_right, descPochhammer_one, descPochhammer_zero, eval_one, one_mul, eval_mul,
      eval_sub, eval_X, eval_natCast, Nat.cast_one]; field_simp; ring
  have e3 : ∀ x : ℚ, x ≠ 0 → ffd 3 x = 2 * x ^ 2 + 4 := by
    intro x hx; simp only [ffd, descPochhammer_succ_right, descPochhammer_one, descPochhammer_zero, eval_one, one_mul, eval_mul,
      eval_sub, eval_X, eval_natCast]; push_cast; field_simp; ring
  have e4 : ∀ x : ℚ, x ≠ 0 → ffd 4 x = -12 * x ^ 2 - 12 := by
    intro x hx; simp only [ffd, descPochhammer_succ_right, descPochhammer_one, descPochhammer_zero, eval_one, one_mul, eval_mul,
      eval_sub, eval_X, eval_natCast]; push_cast; field_simp; ring
  have e5 : ∀ x : ℚ, x ≠ 0 → ffd 5 x = 2 * x ^ 4 + 70 * x ^ 2 + 48 := by
    intro x hx; simp only [ffd, descPochhammer_succ_right, descPochhammer_one, descPochhammer_zero, eval_one, one_mul, eval_mul,
      eval_sub, eval_X, eval_natCast]; push_cast; field_simp; ring
  have e6 : ∀ x : ℚ, x ≠ 0 → ffd 6 x = -30 * x ^ 4 - 450 * x ^ 2 - 240 := by
    intro x hx; simp only [ffd, descPochhammer_succ_right, descPochhammer_one, descPochhammer_zero, eval_one, one_mul, eval_mul,
      eval_sub, eval_X, eval_natCast]; push_cast; field_simp; ring
  intro n h1 h3 x hx
  interval_cases n
  · refine ⟨?_, ?_⟩
    · rw [Matrix.det_unique]
      simp only [Matrix.of_apply, Fin.default_eq_zero, Fin.val_zero, mul_zero, zero_add]
      rw [e1 _ (hx 0)]; simp
    · rw [Matrix.det_unique]
      simp only [Matrix.of_apply, Fin.default_eq_zero, Fin.val_zero, mul_zero, zero_add]
      rw [e2 _ (hx 0)]; simp
  · have i0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have i1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.prod_univ_two, i0, i1,
        Finset.prod_singleton, Finset.prod_empty]
      norm_num
      rw [e1 _ (hx 0), e1 _ (hx 1), e3 _ (hx 0), e3 _ (hx 1)]; ring
    · rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.prod_univ_two, i0, i1,
        Finset.prod_singleton, Finset.prod_empty]
      norm_num [Nat.factorial]
      rw [e2 _ (hx 0), e2 _ (hx 1), e4 _ (hx 0), e4 _ (hx 1)]; ring
  · have i0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
    have i1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
    have i2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
    have h01 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Fin.prod_univ_three, i0, i1, i2, Finset.prod_insert h01,
        Finset.prod_singleton, Finset.prod_empty]
      norm_num
      rw [e1 _ (hx 0), e1 _ (hx 1), e1 _ (hx 2), e3 _ (hx 0), e3 _ (hx 1), e3 _ (hx 2),
        e5 _ (hx 0), e5 _ (hx 1), e5 _ (hx 2)]; ring
    · rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Fin.prod_univ_three, i0, i1, i2, Finset.prod_insert h01,
        Finset.prod_singleton, Finset.prod_empty]
      norm_num [Nat.factorial]
      rw [e2 _ (hx 0), e2 _ (hx 1), e2 _ (hx 2), e4 _ (hx 0), e4 _ (hx 1), e4 _ (hx 2),
        e6 _ (hx 0), e6 _ (hx 1), e6 _ (hx 2)]; ring
